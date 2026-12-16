/- Uniform spacing for countably tall families. Lean 4.19.0, Init only. -/
set_option autoImplicit false
namespace UniformSpacing

abbrev Row := Nat → Prop
abbrev Table := Nat → Row
abbrev Family := Row → Prop

def Often (A : Row) : Prop := ∀ b, ∃ n, b ≤ n ∧ A n
def Covers (A : Table) (S : Row) : Prop :=
  ∀ i, Often (fun n => A i n ∧ S n)
def Tall (F : Family) : Prop :=
  ∀ A : Table, (∀ i, Often (A i)) → ∃ S, F S ∧ Covers A S
def Sub (P Q : Row) : Prop := ∀ n, P n → Q n
def Hereditary (F : Family) : Prop := ∀ P Q, Sub P Q → F Q → F P
def cut (S : Row) (k : Nat) : Row := fun x => S x ∧ x < k
def Closed (F : Family) : Prop := ∀ S, (∀ k, F (cut S k)) → F S
def add (P : Row) (n : Nat) : Row := fun x => P x ∨ x = n
def empty : Row := fun _ => False

def Good (F : Family) (P : Row) : Prop :=
  ∀ A : Table, (∀ i, Often (A i)) → ∃ S, F S ∧ Sub P S ∧ Covers A S

def Spaced (b : Nat) (g : Nat → Nat) (S : Row) : Prop :=
  (∀ x, S x → b ≤ x) ∧ (∀ x y, S x → S y → x < y → g x < y)

def Uniform (F : Family) : Prop :=
  ∃ (b : Nat) (g : Nat → Nat), (∀ n, n ≤ g n) ∧
    (∀ x y, x ≤ y → g x ≤ g y) ∧ ∀ S, Spaced b g S → F S

/- Diagonal enumeration reused from the collection's Preview module. -/
def visit : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    match visit n with
    | (0, b) => (b+1, 0)
    | (a+1, b) => (a, b+1)

theorem along (a b : Nat) (h : ∃ n, visit n = (a+b, 0)) :
    ∃ n, visit n = (a, b) := by
  induction b generalizing a with
  | zero => exact h
  | succ b ih =>
    obtain ⟨n, hn⟩ := ih (a+1) (by rwa [show a+1+b = a+(b+1) by omega])
    exact ⟨n+1, by rw [visit, hn]⟩

theorem visits (a b : Nat) : ∃ n, visit n = (a, b) := by
  apply along
  generalize a + b = m
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := along 0 m (by simpa using ih)
    exact ⟨n+1, by rw [visit, hn]⟩

theorem emptyGood {F : Family} (h : Tall F) : Good F empty := by
  intro A hA
  obtain ⟨S, hs, hits⟩ := h A hA
  exact ⟨S, hs, fun _ he => False.elim he, hits⟩

theorem goodMember {F : Family} (down : Hereditary F) {P : Row} (h : Good F P) :
    F P := by
  obtain ⟨S, hs, hp, _⟩ := h (fun _ _ => True) (fun _ k => ⟨k, Nat.le_refl _, trivial⟩)
  exact down P S hp hs

theorem cofinite {F : Family} {P : Row} (h : Good F P) :
    ∃ b, ∀ n, b ≤ n → Good F (add P n) := by
  classical
  let bad : Row := fun n => ¬ Good F (add P n)
  by_cases ub : Often bad
  · have witness (n : Nat) : ∃ A : Table, (∀ i, Often (A i)) ∧
        (bad n → ∀ S, F S → Sub (add P n) S → ¬ Covers A S) := by
      by_cases hn : bad n
      · apply Classical.byContradiction; intro none
        apply hn
        intro A hA
        apply Classical.byContradiction; intro impossible
        apply none
        exact ⟨A, hA, fun _ S hs hp hits => impossible ⟨S, hs, hp, hits⟩⟩
      · exact ⟨fun _ _ => True, fun _ k => ⟨k, Nat.le_refl _, trivial⟩,
          fun hbad => False.elim (hn hbad)⟩
    let T := fun n => Classical.choose (witness n)
    have spec := fun n => Classical.choose_spec (witness n)
    let W : Table := fun i => if i = 0 then bad else T (visit (i-1)).1 (visit (i-1)).2
    have big : ∀ i, Often (W i) := by
      intro i
      cases i with
      | zero => exact ub
      | succ j => simpa [W, T] using (spec (visit j).1).1 (visit j).2
    obtain ⟨S, hs, hp, hits⟩ := h W big
    obtain ⟨n, _, hn, selected⟩ := hits 0 0
    have inc : Sub (add P n) S := by
      intro x hx
      rcases hx with hx | hx
      · exact hp x hx
      · exact hx.symm ▸ selected
    apply False.elim
    apply (spec n).2 hn S hs inc
    intro i
    obtain ⟨m, hm⟩ := visits n i
    have eq : W (m+1) = T n i := by simp [W, hm]
    have pick := hits (m+1)
    rw [eq] at pick
    exact pick
  · apply Classical.byContradiction; intro none
    apply ub
    intro k
    apply Classical.byContradiction; intro absent
    apply none
    refine ⟨k, ?_⟩
    intro n hn
    apply Classical.byContradiction; intro neg
    exact absent ⟨n, hn, neg⟩

theorem finiteBound (f : Row → Nat) (k : Nat) :
    ∃ M, ∀ P : Row, (∀ x, P x → x < k) → f P ≤ M := by
  classical
  induction k generalizing f with
  | zero =>
    refine ⟨f empty, ?_⟩
    intro P small
    have e : P = empty := funext fun x => propext
      ⟨fun hx => Nat.not_lt_zero _ (small x hx), fun hx => False.elim hx⟩
    rw [e]
    exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih f
    obtain ⟨b, hb⟩ := ih (fun Q => f (add Q k))
    refine ⟨max a b, ?_⟩
    intro P small
    by_cases hp : P k
    · have e : P = add (cut P k) k := by
        funext x
        apply propext
        constructor
        · intro h
          have lt := small x h
          by_cases he : x = k
          · exact Or.inr he
          · exact Or.inl ⟨h, by omega⟩
        · intro h
          rcases h with h | h
          · exact h.1
          · exact h.symm ▸ hp
      exact Nat.le_trans (by rw [e]; exact hb (cut P k) (fun _ h => h.2)) (Nat.le_max_right a b)
    · apply Nat.le_trans (ha P _) (Nat.le_max_left a b)
      intro x hx
      have hxk : x ≠ k := fun he => hp (he ▸ hx)
      have := small x hx
      omega

def envelope (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (envelope f n) (max (n+1) (f (n+1)))

theorem majorant (f : Nat → Nat) (n : Nat) :
    n ≤ envelope f n ∧ f n ≤ envelope f n := by
  cases n <;> simp [envelope] <;> omega

theorem rising (f : Nat → Nat) (x y : Nat) (h : x ≤ y) :
    envelope f x ≤ envelope f y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

theorem latest (S : Row) (k : Nat) :
    (∀ m, S m → k ≤ m) ∨ (∃ m, S m ∧ m < k ∧ ∀ t, S t → t < k → t ≤ m) := by
  classical
  induction k with
  | zero => exact Or.inl (fun _ _ => Nat.zero_le _)
  | succ k ih =>
    by_cases sk : S k
    · exact Or.inr ⟨k, sk, Nat.lt_succ_self _, fun _ _ ht => Nat.le_of_lt_succ ht⟩
    have ne : ∀ x, S x → x ≠ k := fun _ h e => sk (e ▸ h)
    rcases ih with h | ⟨m, hm, lt, top⟩
    · exact Or.inl (fun x hx => by have := ne x hx; have := h x hx; omega)
    · exact Or.inr ⟨m, hm, by omega, fun x hx lt => top x hx (by have := ne x hx; omega)⟩

theorem uniformOfTall {F : Family} (down : Hereditary F) (closed : Closed F)
    (tall : Tall F) : Uniform F := by
  classical
  have bound (P : Row) : ∃ b, Good F P → ∀ n, b ≤ n → Good F (add P n) := by
    by_cases hp : Good F P
    · obtain ⟨b, hb⟩ := cofinite hp
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun good => False.elim (hp good)⟩
  let f := fun P => Classical.choose (bound P)
  let m := fun k => Classical.choose (finiteBound f (k+1))
  let g := envelope m
  refine ⟨f empty, g, fun n => (majorant m n).1, rising m, ?_⟩
  intro S space
  apply closed
  have allGood (k : Nat) : Good F (cut S k) := by
    induction k with
    | zero =>
      have e : cut S 0 = empty := by funext x; simp [cut, empty]
      rw [e]
      exact emptyGood tall
    | succ n ih =>
      by_cases hn : S n
      · have e : cut S (n+1) = add (cut S n) n := by
          funext x
          apply propext
          constructor
          · rintro ⟨hx, lt⟩
            by_cases eq : x = n
            · exact Or.inr eq
            · exact Or.inl ⟨hx, by omega⟩
          · intro h
            rcases h with ⟨hx, lt⟩ | eq
            · exact ⟨hx, by omega⟩
            · subst x
              exact ⟨hn, Nat.lt_succ_self _⟩
        rw [e]
        apply Classical.choose_spec (bound (cut S n)) ih n
        change f (cut S n) ≤ n
        rcases latest S n with none | ⟨x, sx, lt, last⟩
        · have zero : cut S n = empty := by
            funext t
            exact propext ⟨fun ht => Nat.not_lt_of_ge (none t ht.1) ht.2,
              fun ht => False.elim ht⟩
          rw [zero]
          exact space.1 n hn
        · have cap : f (cut S n) ≤ m x :=
            Classical.choose_spec (finiteBound f (x+1)) (cut S n)
              (fun t ht => Nat.lt_succ_of_le (last t ht.1 ht.2))
          exact Nat.le_trans cap (Nat.le_trans (majorant m x).2
            (Nat.le_of_lt (space.2 x n sx hn lt)))
      · have e : cut S (n+1) = cut S n := by
          funext x
          have ne : S x → x ≠ n := fun h he => hn (he ▸ h)
          apply propext
          constructor
          · rintro ⟨hx, lt⟩
            exact ⟨hx, by have := ne hx; omega⟩
          · rintro ⟨hx, lt⟩
            exact ⟨hx, by omega⟩
        rwa [e]
  exact fun k => goodMember down (allGood k)

theorem spacedHits (b : Nat) (g : Nat → Nat) (ge : ∀ x, x ≤ g x)
    (A : Table) (hA : ∀ i, Often (A i)) : ∃ S, Spaced b g S ∧ Covers A S := by
  let pick := fun i t => Classical.choose (hA i t)
  have choose (i t : Nat) : t ≤ pick i t ∧ A i (pick i t) :=
    Classical.choose_spec (hA i t)
  let t : Nat → Nat := Nat.rec b (fun n u =>
    g (pick (visit n).1 (max u (visit n).2)) + 1)
  let p := fun n => pick (visit n).1 (max (t n) (visit n).2)
  have spec (n) : max (t n) (visit n).2 ≤ p n ∧ A (visit n).1 (p n) := choose _ _
  have step (n) : g (p n) < p (n+1) :=
    Nat.le_trans (Nat.le_max_left (t (n+1)) (visit (n+1)).2) (spec (n+1)).1
  have mono (x y : Nat) (h : x ≤ y) : p x ≤ p y := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step n _ ih => exact Nat.le_trans ih (Nat.le_trans (ge _) (Nat.le_of_lt (step n)))
  refine ⟨fun x => ∃ n, p n = x, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_left b (visit 0).2) (spec 0).1)
      (mono 0 n (Nat.zero_le _))
  · rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩ lt
    have nm : n < m := Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (mono m n h) lt)
    exact Nat.lt_of_lt_of_le (step n) (mono (n+1) m nm)
  · intro i k
    obtain ⟨n, hn⟩ := visits i k
    have z := spec n
    rw [hn] at z
    exact ⟨p n, Nat.le_trans (Nat.le_max_right _ _) z.1, z.2, n, rfl⟩

theorem tallOfUniform {F : Family} (h : Uniform F) : Tall F := by
  obtain ⟨b, g, ge, _, valid⟩ := h
  intro A hA
  obtain ⟨S, sp, hits⟩ := spacedHits b g ge A hA
  exact ⟨S, valid S sp, hits⟩

theorem criterion (F : Family) (down : Hereditary F) (closed : Closed F) :
    Tall F ↔ Uniform F :=
  ⟨uniformOfTall down closed, tallOfUniform⟩

theorem intersection {F H : Family} (df : Hereditary F) (cf : Closed F)
    (dh : Hereditary H) (ch : Closed H) (tf : Tall F) (th : Tall H) :
    Tall (fun S => F S ∧ H S) := by
  obtain ⟨b, g, ge, _, sf⟩ := uniformOfTall df cf tf
  obtain ⟨c, h, _, _, sh⟩ := uniformOfTall dh ch th
  intro A hA
  obtain ⟨S, space, hits⟩ := spacedHits (max b c) (fun n => max (g n) (h n))
    (fun n => Nat.le_trans (ge n) (Nat.le_max_left _ _)) A hA
  refine ⟨S, ⟨sf S ⟨?_, ?_⟩, sh S ⟨?_, ?_⟩⟩, hits⟩
  · exact fun x hx => Nat.le_trans (Nat.le_max_left _ _) (space.1 x hx)
  · exact fun x y hx hy lt => Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (space.2 x y hx hy lt)
  · exact fun x hx => Nat.le_trans (Nat.le_max_right _ _) (space.1 x hx)
  · exact fun x y hx hy lt => Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (space.2 x y hx hy lt)

/- Resource families. Every inequality is tested on each finite sublist. -/
def Budget {J : Type} (b c : J → Nat → Nat) (S : Row) : Prop :=
  ∀ j N (xs : List Nat), xs.Nodup → (∀ n ∈ xs, S n ∧ n ≤ N) →
    (xs.map (c j)).sum ≤ b j N

theorem budgetDown {J : Type} (b c : J → Nat → Nat) : Hereditary (Budget b c) := by
  intro S T sub ok j N xs nd mem
  exact ok j N xs nd (fun n hn => ⟨sub n (mem n hn).1, (mem n hn).2⟩)

theorem budgetClosed {J : Type} (b c : J → Nat → Nat) : Closed (Budget b c) := by
  intro S h j N xs nd mem
  apply h (N+1) j N xs nd
  intro n hn
  obtain ⟨hs, le⟩ := mem n hn
  exact ⟨⟨hs, Nat.lt_succ_of_le le⟩, le⟩

theorem budgetCriterion {J : Type} (b c : J → Nat → Nat) :
    Tall (Budget b c) ↔ Uniform (Budget b c) :=
  criterion _ (budgetDown b c) (budgetClosed b c)

def cost (j _ : Nat) : Nat := j + 1
def cap (d j N : Nat) : Nat := d * (j+1) + N
def SizeAtMost (d : Nat) (S : Row) : Prop :=
  ∀ xs : List Nat, xs.Nodup → (∀ n ∈ xs, S n) → xs.length ≤ d

theorem listBound (xs : List Nat) : ∃ N, ∀ n ∈ xs, n ≤ N := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨max x N, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with e | mem
    · subst n
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (h n mem) (Nat.le_max_right _ _)

theorem totalCost (xs : List Nat) (j : Nat) :
    (xs.map (cost j)).sum = xs.length * (j+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
    unfold cost
    omega

theorem exactSize (d : Nat) (S : Row) :
    Budget (cap d) cost S ↔ SizeAtMost d S := by
  constructor
  · intro ok xs nd mem
    obtain ⟨N, h⟩ := listBound xs
    have le := ok N N xs nd (fun n hn => ⟨mem n hn, h n hn⟩)
    rw [totalCost, cap] at le
    apply Nat.le_of_not_lt
    intro lt
    have lower := Nat.mul_le_mul_right (N+1) (show d+1 ≤ xs.length from lt)
    rw [Nat.succ_mul] at lower
    omega
  · intro small j N xs nd mem
    rw [totalCost, cap]
    have le := small xs nd (fun n hn => (mem n hn).1)
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_add_right _ _)

theorem slack (d j n : Nat) : cost j n + n ≤ cap (d+1) j n := by
  rw [cost, cap, Nat.succ_mul]
  omega

theorem many {S : Row} (h : Often S) (d : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ (∀ n ∈ xs, S n) ∧ xs.length = d := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨xs, nd, mem, size⟩ := ih
    obtain ⟨N, bound⟩ := listBound xs
    obtain ⟨n, lt, sn⟩ := h (N+1)
    have absent : n ∉ xs := fun hn => Nat.not_lt_of_ge (bound n hn) lt
    refine ⟨n :: xs, List.nodup_cons.mpr ⟨absent, nd⟩, ?_, by simp [size]⟩
    intro m hm
    rcases List.mem_cons.mp hm with eq | inside
    · exact eq.symm ▸ sn
    · exact mem m inside

theorem obstruction (d : Nat) : ¬ Tall (Budget (cap d) cost) := by
  intro h
  obtain ⟨S, ok, hits⟩ := h (fun _ _ => True) (fun _ k => ⟨k, Nat.le_refl _, trivial⟩)
  have unb : Often S := by
    intro k
    obtain ⟨n, le, _, sn⟩ := hits 0 k
    exact ⟨n, le, sn⟩
  obtain ⟨xs, nd, mem, size⟩ := many unb (d+1)
  have le := (exactSize d S).mp ok xs nd mem
  omega

end UniformSpacing
