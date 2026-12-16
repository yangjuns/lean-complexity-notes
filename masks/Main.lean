/- Recurrent selection with nested read masks and directed conflicts.
   The trace and diagonal enumeration below are reused from the
   companion note on prefix lookahead, version 1.6.0. -/
set_option autoImplicit false
namespace Preview

abbrev SetN := Nat → Prop
abbrev Table := Nat → SetN
def Often (P : SetN) : Prop := ∀ k, ∃ n, k ≤ n ∧ P n
def Hits (C : Table) (S : SetN) : Prop :=
  ∀ i, Often (C i) → Often (fun n => C i n ∧ S n)

/- One time-indexed fixed point will serve for both the output and the input. -/
def Past (X Y : Table) (n : Nat) : Prop := ∀ t, t < n → X t = Y t
def Causal (T : Table → Table) : Prop := ∀ n X Y, Past X Y n → T X n = T Y n

def fill (T : Table → Table) : Nat → Table
  | 0 => fun _ _ => False
  | n+1 => fun m => if m = n then T (fill T n) m else fill T n m

def trace (T : Table → Table) : Table := fun n => T (fill T n) n

theorem builtPrefix (T : Table → Table) (n : Nat) : Past (fill T n) (trace T) n := by
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t h
    by_cases he : t = n
    · subst t
      simp [fill, trace]
    · simpa only [fill, if_neg he] using ih t (by omega)

theorem fixed {T : Table → Table} (h : Causal T) (n : Nat) :
    trace T n = T (trace T) n := h n _ _ (builtPrefix T n)

/- The diagonal enumeration from the previous note. Each row has requests
   with arbitrarily large indices. -/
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

theorem coordinates (s : Nat) : (visit s).1 ≤ s ∧ (visit s).2 ≤ s := by
  induction s with
  | zero => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ s ih =>
    rw [visit]
    cases h : visit s with
    | mk a b =>
      rw [h] at ih
      cases a <;> simp only at ih ⊢ <;> omega

def row (s : Nat) : Nat := (visit s).1

end Preview

/- Read masks and directed conflict sets. Both are indexed by decision time.
   A row of the mask names columns, never the rows of the input table. -/
set_option autoImplicit false
namespace Masked
open Preview

def LocallyFinite (A : Table) : Prop :=
  ∀ n, ∃ k, ∀ m, A n m → m < k

def Forward (E : Table) : Prop :=
  ∀ x y, E x y → x < y

def HasPast (W : Table) : Prop :=
  ∀ n m, m ≤ n → W n m

def Nested (W : Table) : Prop :=
  ∀ a b, a ≤ b → ∀ m, W a m → W b m

def Covered (W E : Table) : Prop :=
  ∃ b, ∀ x, b ≤ x → ∀ y, E x y → W x y

def ReadsMask (W : Table) (F : Table → SetN) : Prop :=
  ∀ n C D, (∀ i m, W n m → (C i m ↔ D i m)) → (F C n ↔ F D n)

def SafeTail (E : Table) (S : SetN) (k : Nat) : Prop :=
  ∀ x y, k ≤ x → E x y → S x → S y → False

def Feasible (W E : Table) : Prop :=
  ∃ F : Table → SetN, ReadsMask W F ∧ ∀ C, Hits C (F C) ∧ ∃ k, SafeTail E (F C) k

end Masked

namespace Masked
open Preview

/-- Sparse conflict pairs give a two-row obstruction. The hidden endpoint
    need not lie beyond the largest readable column of its own decision. -/
theorem necessary {W E : Table} (fin : LocallyFinite W) (future : Forward E)
    (good : Feasible W E) : Covered W E := by
  obtain ⟨F, reads, works⟩ := good
  apply Classical.byContradiction
  intro bad
  have can (b : Nat) : ∃ p : Nat × Nat, b ≤ p.1 ∧ E p.1 p.2 ∧ ¬ W p.1 p.2 := by
    apply Classical.byContradiction
    intro none
    apply bad
    refine ⟨b, ?_⟩
    intro x bx y edge
    apply Classical.byContradiction
    exact fun hidden => none ⟨(x, y), bx, edge, hidden⟩

  -- Start each later pair beyond both the endpoint and the whole read mask.
  let pick (b : Nat) := Classical.choose (can b)
  let top (n : Nat) := Classical.choose (fin n)
  let cut : Nat → Nat := Nat.rec (motive := fun _ => Nat) 0
    (fun _ b => max (pick b).2 (top (pick b).1) + 1)
  let x (i : Nat) := (pick (cut i)).1
  let y (i : Nat) := (pick (cut i)).2
  have pair (i : Nat) : cut i ≤ x i ∧ E (x i) (y i) ∧ ¬ W (x i) (y i) :=
    Classical.choose_spec (can (cut i))
  have forward (i : Nat) : x i < y i := future _ _ (pair i).2.1
  have step (i : Nat) : max (y i) (top (x i)) < x (i + 1) := (pair (i + 1)).1
  have ordered (i j : Nat) (ij : i < j) : y i < x j ∧ top (x i) < x j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst j
        have := step i
        omega
      · have := ih (by omega)
        have := forward j
        have := step j
        omega
  have high (i : Nat) : i ≤ x i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := forward i
      have := step i
      omega
  have hidden (i j : Nat) (le : i ≤ j) : ¬ W (x i) (y j) := by
    by_cases eq : i = j
    · subst j
      exact (pair i).2.2
    intro seen
    have bound : y j < top (x i) := Classical.choose_spec (fin (x i)) _ seen
    have := (ordered i j (by omega)).2
    have := forward j
    omega

  -- The trace is indexed by pairs. Its bit at i supplies row 1 at y i.
  let input : Table → Table := fun X r t =>
    (r = 0 ∧ ∃ i, x i = t) ∨ (r = 1 ∧ ∃ i, y i = t ∧ X i 0)
  let decideAt : Table → Table := fun X i _ => F (input X) (x i)
  have causal : Causal decideAt := by
    intro i X Y old
    funext r
    apply propext
    change F (input X) (x i) ↔ F (input Y) (x i)
    apply reads
    intro a t seen
    unfold input
    apply or_congr Iff.rfl
    apply and_congr Iff.rfl
    apply exists_congr
    intro j
    apply and_congr_right
    intro eq
    have earlier : j < i := Nat.lt_of_not_ge (fun le => hidden i j le (eq.symm ▸ seen))
    rw [old j earlier]
  let C := input (trace decideAt)
  have bit (i : Nat) : trace decideAt i 0 ↔ F C (x i) :=
    Iff.of_eq (congrFun (fixed causal i) 0)

  -- The same table must be hit in row 0, then in row 1 beyond x k.
  obtain ⟨hit, k, safe⟩ := works C
  have first : Often (C 0) := by
    intro b
    exact ⟨x b, high b, .inl ⟨rfl, b, rfl⟩⟩
  have second : Often (C 1) := by
    intro b
    obtain ⟨t, large, point, chosen⟩ := hit 0 first b
    obtain ⟨i, rfl⟩ : ∃ i, x i = t := by simpa [C, input] using point
    exact ⟨y i, Nat.le_trans large (Nat.le_of_lt (forward i)),
      .inr ⟨rfl, i, rfl, (bit i).mpr chosen⟩⟩
  obtain ⟨t, large, point, chosen⟩ := hit 1 second (x k)
  obtain ⟨i, rfl, one⟩ : ∃ i, y i = t ∧ trace decideAt i 0 := by
    simpa [C, input] using point
  have late : k ≤ i := Nat.le_of_not_lt (fun lt => Nat.not_lt_of_le large (ordered i k lt).1)
  exact safe (x i) (y i) (Nat.le_trans late (high i)) (pair i).2.1 ((bit i).mp one) chosen

end Masked

namespace Masked
open Preview

/- Wait until the uniform coverage threshold b. Request r is released
   at time r, so a service of visit r = (i,k) always hits row i at or
   beyond k. Only the current column and its outgoing edges are inspected. -/
def visible (E : Table) (b : Nat) (C X : Table) (n r : Nat) : Prop :=
  b ≤ n ∧ r ≤ n ∧ (∀ t, t < n → ¬ X t r) ∧
    ∃ m, (m = n ∨ E n m) ∧ C (row r) m

def step (E : Table) (b : Nat) (C X : Table) (n r : Nat) : Prop :=
  visible E b C X n r ∧ C (row r) n ∧
    (∀ s, s < r → ¬ visible E b C X n s) ∧
    (∀ t, t < n → (∃ s, X t s) → ¬ E t n)

theorem localStep {E C D X Y : Table} {b n : Nat} (past : Past X Y n)
    (same : b ≤ n → ∀ i, i ≤ n → ∀ m, m = n ∨ E n m → (C i m ↔ D i m)) :
    step E b C X n = step E b D Y n := by
  have vis (r : Nat) : visible E b C X n r ↔ visible E b D Y n r := by
    apply and_congr_right
    intro low
    apply and_congr_right
    intro le
    apply and_congr
    · apply forall_congr'
      intro t
      apply forall_congr'
      intro lt
      rw [past t lt]
    · apply exists_congr
      intro m
      apply and_congr_right
      exact same low _ (Nat.le_trans (coordinates r).1 le) m
  funext r
  apply propext
  unfold step
  rw [vis r]
  apply and_congr_right
  intro ready
  apply and_congr (same ready.1 _ (Nat.le_trans (coordinates r).1 ready.2.1) n (.inl rfl))
  apply and_congr
  · simp only [vis]
  · apply forall_congr'
    intro t
    apply forall_congr'
    intro lt
    rw [past t lt]

def service (E : Table) (b : Nat) (C : Table) := trace (step E b C)
def select (E : Table) (b : Nat) (C : Table) : SetN := fun n => ∃ r, service E b C n r

theorem serviceRule (E : Table) (b : Nat) (C : Table) (n : Nat) :
    service E b C n = step E b C (service E b C) n :=
  fixed (T := step E b C) (fun _ _ _ p => localStep p (fun _ _ _ _ _ => Iff.rfl)) n

theorem reads {W E : Table} {b : Nat} (past : HasPast W) (nested : Nested W)
    (cover : ∀ x, b ≤ x → ∀ y, E x y → W x y) : ReadsMask W (select E b) := by
  intro n C D same
  have eq : ∀ t, t ≤ n → service E b C t = service E b D t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro le
      rw [serviceRule E b C t, serviceRule E b D t]
      apply localStep
      · exact fun u hu => ih u hu (by omega)
      · intro low i _ m region
        apply same
        rcases region with ht | edge
        · subst m
          exact past n t le
        · exact nested t n le m (cover t low m edge)
  unfold select
  rw [eq n (Nat.le_refl n)]

/- Finitely many earlier decisions have a common bound on all their
   outgoing neighbors, even without a uniform bound on the row sizes. -/
theorem earlyBound {E : Table} (finiteE : LocallyFinite E) (a : Nat) :
    ∃ k, ∀ t, t < a → ∀ m, E t m → m < k := by
  induction a with
  | zero => exact ⟨0, by intro t lt; omega⟩
  | succ a ih =>
    obtain ⟨k, earlier⟩ := ih
    obtain ⟨l, last⟩ := finiteE a
    refine ⟨max k l, ?_⟩
    intro t lt m edge
    by_cases h : t = a
    · subst t
      exact Nat.lt_of_lt_of_le (last m edge) (Nat.le_max_right k l)
    · exact Nat.lt_of_lt_of_le (earlier t (by omega) m edge) (Nat.le_max_left k l)

theorem serveOne {E : Table} (finiteE : LocallyFinite E) (b : Nat)
    (C : Table) (r N : Nat)
    (older : ∀ n, N ≤ n → ∀ s, s < r → ¬ visible E b C (service E b C) n s)
    (freq : Often (C (row r))) : ∃ t, service E b C t r := by
  apply Classical.byContradiction
  intro missed
  let a := max N (max b r)
  obtain ⟨k, bound⟩ := earlyBound finiteE a
  obtain ⟨m, far, point⟩ := freq (max a k)
  have seen (t : Nat) (low : a ≤ t) (reach : m = t ∨ E t m) :
      visible E b C (service E b C) t r :=
    ⟨by omega, by omega, fun u _ hit => missed ⟨u, hit⟩, m, reach, point⟩
  apply missed
  refine ⟨m, ?_⟩
  rw [serviceRule E b C m]
  refine ⟨seen m (by omega) (.inl rfl), point, older m (by omega), ?_⟩
  rintro t lt ⟨s, hit⟩ edge
  have late : a ≤ t := Nat.le_of_not_lt (fun early => by
    have := bound t early m edge
    omega)
  by_cases eq : s = r
  · subst s
    exact missed ⟨t, hit⟩
  rw [serviceRule E b C t] at hit
  by_cases early : s < r
  · exact older t (by omega) s early hit.1
  · exact hit.2.2.1 r (by omega) (seen t late (.inr edge))

theorem priority {E : Table} (finiteE : LocallyFinite E) (future : Forward E)
    (b : Nat) (C : Table) (r : Nat) :
    ∃ N, ∀ n, N ≤ n → ∀ s, s < r → ¬ visible E b C (service E b C) n s := by
  induction r with
  | zero => exact ⟨0, by intro n h s lt; omega⟩
  | succ r ih =>
    obtain ⟨N, older⟩ := ih
    have gone : ∃ k, ∀ n, k ≤ n → ¬ visible E b C (service E b C) n r := by
      by_cases freq : Often (C (row r))
      · obtain ⟨t, hit⟩ := serveOne finiteE b C r N older freq
        exact ⟨t+1, fun n le vis => vis.2.2.1 t le hit⟩
      · apply Classical.byContradiction
        intro no
        apply freq
        intro k
        apply Classical.byContradiction
        intro empty
        apply no
        refine ⟨k, ?_⟩
        rintro n low ⟨_, _, _, m, reach, point⟩
        apply empty
        refine ⟨m, ?_, point⟩
        rcases reach with eq | edge
        · exact eq.symm ▸ low
        · exact Nat.le_trans low (Nat.le_of_lt (future n m edge))
    obtain ⟨k, passed⟩ := gone
    refine ⟨max k N, ?_⟩
    intro n le s lt
    by_cases eq : s = r
    · subst s
      exact passed n (by omega)
    · exact older n (by omega) s (by omega)

theorem recurrent {E : Table} (finiteE : LocallyFinite E) (future : Forward E)
    (b : Nat) (C : Table) : Hits C (select E b C) := by
  intro i freq k
  obtain ⟨r, hr⟩ := visits i k
  have right := (coordinates r).2
  rw [hr] at right
  have index : row r = i := by rw [row, hr]
  obtain ⟨N, older⟩ := priority finiteE future b C r
  obtain ⟨t, hit⟩ := serveOne finiteE b C r N older (by rwa [index])
  have tick := hit
  rw [serviceRule E b C t] at tick
  exact ⟨t, Nat.le_trans right tick.1.2.1, index ▸ tick.2.1, r, hit⟩

theorem sufficient {W E : Table} (finiteE : LocallyFinite E) (future : Forward E)
    («prefix» : HasPast W) (nested : Nested W) (fits : Covered W E) : Feasible W E := by
  obtain ⟨b, cover⟩ := fits
  refine ⟨select E b, reads «prefix» nested cover, fun C => ⟨recurrent finiteE future b C, 0, ?_⟩⟩
  rintro x y _ edge hx ⟨r, hy⟩
  rw [serviceRule E b C y] at hy
  exact hy.2.2.2 x (future x y edge) hx edge

end Masked

namespace Masked
open Preview

/-- A single selector works on all tables. Its conflict cutoff may depend
    on the input, even though the necessary coverage bound is uniform. -/
theorem exactMask (W E : Table) (finiteW : LocallyFinite W)
    (finiteE : LocallyFinite E) (future : Forward E)
    (past : HasPast W) (nested : Nested W) :
    Feasible W E ↔ Covered W E :=
  ⟨necessary finiteW future, sufficient finiteE future past nested⟩

end Masked
