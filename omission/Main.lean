set_option autoImplicit false
namespace LocalOmission

structure Frame (F : Type) where
  bits : F → Nat
  rank : F → Nat
  valid : F → Prop
  base : F → Prop
  branch : F → F → F → Prop

variable {F : Type} (D : Frame F)

def Legal : Prop :=
  ∀ f g h, D.branch f g h →
    D.bits g = D.bits f ∧ D.bits h = D.bits f ∧
    D.rank g < D.rank f ∧ D.rank h < D.rank f ∧
    (D.valid f ↔ D.valid g ∧ D.valid h)

def TotalOnTruth : Prop :=
  ∀ f, D.valid f → ¬ D.base f → ∃ g h, D.branch f g h

def Missing (C : F → Prop) (n : Nat) : Prop :=
  ∃ f, D.bits f = n ∧ D.valid f ∧ ¬ C f

def Defect (C : F → Prop) (n : Nat) : Prop :=
  (∃ f, D.bits f = n ∧ D.valid f ∧ D.base f ∧ ¬ C f) ∨
  (∃ f g h, D.bits f = n ∧ D.branch f g h ∧ C g ∧ C h ∧ ¬ C f)

theorem descend (C : F → Prop) (law : Legal D) (full : TotalOnTruth D)
    (n : Nat) (missing : Missing D C n) : Defect D C n := by
  obtain ⟨f, hn, ht, hc⟩ := missing
  suffices ∀ r x, D.rank x = r → D.bits x = n → D.valid x → ¬ C x → Defect D C n from
    this _ f rfl hn ht hc
  intro r
  induction r using Nat.strongRecOn with
  | ind r prev =>
    intro x hr hlen hx no
    by_cases b : D.base x
    · exact Or.inl ⟨x, hlen, hx, b, no⟩
    obtain ⟨g,h,split⟩ := full x hx b
    obtain ⟨lg,lh,rg,rh,v⟩ := law x g h split
    obtain ⟨vg,vh⟩ := v.mp hx
    by_cases cg : C g
    · by_cases ch : C h
      · exact Or.inr ⟨x,g,h,hlen,split,cg,ch,no⟩
      · exact prev _ (hr ▸ rh) h rfl (lh.trans hlen) vh ch
    · exact prev _ (hr ▸ rg) g rfl (lg.trans hlen) vg cg

theorem reflect (C : F → Prop) (law : Legal D) (sound : ∀ f, C f → D.valid f)
    (n : Nat) (gap : Defect D C n) : Missing D C n := by
  rcases gap with ⟨f,hn,ht,_,no⟩ | ⟨f,g,h,hn,b,cg,ch,no⟩
  · exact ⟨f,hn,ht,no⟩
  · obtain ⟨_,_,_,_,v⟩ := law f g h b
    exact ⟨f,hn,v.mpr ⟨sound g cg,sound h ch⟩,no⟩

def Short (R : F → List Bool → Prop) (q : Nat → Nat) (f : F) : Prop :=
  ∃ p, p.length ≤ q (D.bits f) ∧ R f p

theorem localized (law : Legal D) (full : TotalOnTruth D)
    (R : F → List Bool → Prop) (q : Nat → Nat) (sound : ∀ f p, R f p → D.valid f)
    (n : Nat) : Missing D (Short D R q) n ↔ Defect D (Short D R q) n := by
  apply Iff.intro (descend D _ law full n)
  apply reflect D _ law
  rintro f ⟨p,_,checked⟩
  exact sound f p checked

theorem noShort (R : F → List Bool → Prop) (q : Nat → Nat) (f : F) :
    (¬ Short D R q f) ↔ ∀ p, p.length ≤ q (D.bits f) → ¬ R f p := by
  constructor
  · exact fun no p len ok => no ⟨p,len,ok⟩
  · rintro all ⟨p,len,ok⟩
    exact all p len ok

inductive Node where
  | a | b | d
open Node

def partialTree : Frame Node where
  bits := fun _ => 2
  rank := fun x => match x with | a => 0 | _ => 1
  valid := fun _ => True
  base := fun x => x = a
  branch := fun f g h => f = d ∧ g = a ∧ h = a

theorem uncovered :
    Legal partialTree ∧ (¬ TotalOnTruth partialTree) ∧
    (∀ f, f ≠ b → partialTree.valid f) ∧
    Missing partialTree (fun f => f ≠ b) 2 ∧ ¬ Defect partialTree (fun f => f ≠ b) 2 := by
  refine ⟨?_,?_,fun _ _ => trivial,⟨b,rfl,trivial,fun hb => hb rfl⟩,?_⟩
  · rintro f g h ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,Nat.zero_lt_one,Nat.zero_lt_one,iff_of_true trivial ⟨trivial,trivial⟩⟩
  · intro total
    obtain ⟨g,h,ne,_⟩ := total b trivial (by intro e; cases e)
    cases ne
  · rintro (⟨f,_,_,e,no⟩ | ⟨f,g,h,_,⟨e,_,_⟩,_,_,no⟩)
    · exact no (by rw [show f = a from e]; intro hb; cases hb)
    · exact no (by rw [e]; intro hb; cases hb)

end LocalOmission

namespace UnionOmission
open LocalOmission

variable {F I : Type}

def Joined (ids : List I) (C : I → F → Prop) (x : F) : Prop :=
  ∃ i ∈ ids, C i x

def AtBase (D : Frame F) (P : F → Prop) (f : F) : Prop :=
  D.valid f ∧ D.base f ∧ ¬ P f

def AtBranch (D : Frame F) (P : F → Prop) (f g h : F) : Prop :=
  D.branch f g h ∧ P g ∧ P h ∧ ¬ P f

def AtVertex (D : Frame F) (P : F → Prop) (f : F) : Prop :=
  AtBase D P f ∨ ∃ g h, AtBranch D P f g h

def Sound (D : Frame F) (ids : List I) (C : I → F → Prop) : Prop :=
  ∀ i ∈ ids, ∀ x, C i x → D.valid x

def Comparable (D : Frame F) (ids : List I) (C : I → F → Prop) : Prop :=
  ∀ f g h, D.valid f → D.branch f g h →
    (∀ i ∈ ids, C i g → C i h) ∨ (∀ i ∈ ids, C i h → C i g)

variable {D : Frame F} {ids : List I} {C : I → F → Prop} {f g h : F} {n : Nat}

theorem defectAtLength (D : Frame F) (P : F → Prop) (n : Nat) :
    Defect D P n ↔ ∃ f, D.bits f = n ∧ AtVertex D P f := by
  constructor
  · rintro (⟨x, len, gap⟩ | ⟨x, y, z, len, gap⟩)
    · exact ⟨x, len, Or.inl gap⟩
    · exact ⟨x, len, Or.inr ⟨y, z, gap⟩⟩
  · rintro ⟨x, len, gap | ⟨y, z, gap⟩⟩
    · exact Or.inl ⟨x, len, gap⟩
    · exact Or.inr ⟨x, y, z, len, gap⟩

theorem allAtBase (gap : AtBase D (Joined ids C) f) :
    ∀ i ∈ ids, AtBase D (C i) f := by
  intro i hi
  exact ⟨gap.1, gap.2.1, fun cf => gap.2.2 ⟨i, hi, cf⟩⟩

theorem branchMember (gap : AtBranch D (Joined ids C) f g h) {i : I} (hi : i ∈ ids) :
    AtBranch D (C i) f g h ↔ C i g ∧ C i h := by
  constructor
  · exact fun a => ⟨a.2.1, a.2.2.1⟩
  · rintro ⟨cg, ch⟩
    exact ⟨gap.1, cg, ch, fun cf => gap.2.2.2 ⟨i, hi, cf⟩⟩

theorem branchIntersection (gap : AtBranch D (Joined ids C) f g h) :
    (∃ i ∈ ids, AtBranch D (C i) f g h) ↔ ∃ i ∈ ids, C i g ∧ C i h := by
  constructor
  · rintro ⟨i, hi, a⟩
    exact ⟨i, hi, (branchMember gap hi).mp a⟩
  · rintro ⟨i, hi, both⟩
    exact ⟨i, hi, (branchMember gap hi).mpr both⟩

theorem unionOnlyBranch :
    (AtBranch D (Joined ids C) f g h ∧ ¬ ∃ i ∈ ids, AtBranch D (C i) f g h) ↔
    (D.branch f g h ∧ ¬ Joined ids C f ∧ Joined ids C g ∧ Joined ids C h ∧
      ¬ ∃ i ∈ ids, C i g ∧ C i h) := by
  constructor
  · rintro ⟨gap, none⟩
    exact ⟨gap.1, gap.2.2.2, gap.2.1, gap.2.2.1,
      fun both => none ((branchIntersection gap).mpr both)⟩
  · rintro ⟨b, no, cg, ch, apart⟩
    have gap : AtBranch D (Joined ids C) f g h := ⟨b, cg, ch, no⟩
    exact ⟨gap, fun someGap => apart ((branchIntersection gap).mp someGap)⟩

theorem twoColors (P Q : F → Prop) :
    (AtBranch D (fun x => P x ∨ Q x) f g h ∧
      ¬ AtBranch D P f g h ∧ ¬ AtBranch D Q f g h) ↔
    (D.branch f g h ∧ ¬ P f ∧ ¬ Q f ∧
      ((P g ∧ ¬ Q g ∧ ¬ P h ∧ Q h) ∨ (¬ P g ∧ Q g ∧ P h ∧ ¬ Q h))) := by
  constructor
  · rintro ⟨⟨b, cg, ch, no⟩, left, right⟩
    have np : ¬ P f := fun p => no (Or.inl p)
    have nq : ¬ Q f := fun q => no (Or.inr q)
    have lp : P g → P h → False := fun x y => left ⟨b, x, y, np⟩
    have rq : Q g → Q h → False := fun x y => right ⟨b, x, y, nq⟩
    refine ⟨b, np, nq, ?_⟩
    rcases cg with p | q
    · have y := ch.resolve_left (lp p)
      exact Or.inl ⟨p, fun x => rq x y, lp p, y⟩
    · have y := ch.resolve_right (rq q)
      exact Or.inr ⟨fun x => lp x y, q, y, rq q⟩
  · rintro ⟨b, np, nq, colors⟩
    have no : ¬ (P f ∨ Q f) := fun pf => pf.elim np nq
    rcases colors with ⟨pg, ng, nh, qh⟩ | ⟨ng, qg, ph, nh⟩
    · exact ⟨⟨b, Or.inl pg, Or.inr qh, no⟩, fun a => nh a.2.2.1, fun a => ng a.2.1⟩
    · exact ⟨⟨b, Or.inr qg, Or.inl ph, no⟩, fun a => ng a.2.1, fun a => nh a.2.2.1⟩

theorem vertexWitness (active : ids ≠ []) (gap : AtVertex D (Joined ids C) f) :
    (∃ i ∈ ids, AtVertex D (C i) f) ↔
    (D.valid f ∧ D.base f) ∨
      ∃ g h, D.branch f g h ∧ ∃ i ∈ ids, C i g ∧ C i h := by
  have no : ¬ Joined ids C f := by
    rcases gap with a | ⟨_, _, a⟩
    · exact a.2.2
    · exact a.2.2.2
  constructor
  · rintro ⟨i, hi, a | ⟨x, y, a⟩⟩
    · exact Or.inl ⟨a.1, a.2.1⟩
    · exact Or.inr ⟨x, y, a.1, i, hi, a.2.1, a.2.2.1⟩
  · rintro (⟨truth, base⟩ | ⟨x, y, b, i, hi, cx, cy⟩)
    · cases ids with
      | nil => exact False.elim (active rfl)
      | cons i tail =>
        have hi : i ∈ i :: tail := List.mem_cons_self
        exact ⟨i, hi, Or.inl ⟨truth, base, fun cf => no ⟨i, hi, cf⟩⟩⟩
    · exact ⟨i, hi, Or.inr ⟨x, y, b, cx, cy, fun cf => no ⟨i, hi, cf⟩⟩⟩

theorem joinedSound (sound : Sound D ids C) : ∀ x, Joined ids C x → D.valid x := by
  rintro x ⟨i, hi, cx⟩
  exact sound i hi x cx

theorem comparableBranch (law : Legal D) (sound : Sound D ids C)
    (chain : Comparable D ids C) (gap : AtBranch D (Joined ids C) f g h) :
    ∃ i ∈ ids, AtBranch D (C i) f g h := by
  have truth := (law f g h gap.1).2.2.2.2.mpr
    ⟨joinedSound sound g gap.2.1, joinedSound sound h gap.2.2.1⟩
  apply (branchIntersection gap).mpr
  rcases chain f g h truth gap.1 with le | ge
  · obtain ⟨i, hi, cg⟩ := gap.2.1
    exact ⟨i, hi, cg, le i hi cg⟩
  · obtain ⟨i, hi, ch⟩ := gap.2.2.1
    exact ⟨i, hi, ge i hi ch, ch⟩

theorem comparableVertex (active : ids ≠ []) (law : Legal D) (sound : Sound D ids C)
    (chain : Comparable D ids C) (gap : AtVertex D (Joined ids C) f) :
    ∃ i ∈ ids, AtVertex D (C i) f := by
  rcases gap with a | ⟨x, y, a⟩
  · cases ids with
    | nil => exact False.elim (active rfl)
    | cons i tail =>
      have hi : i ∈ i :: tail := List.mem_cons_self
      exact ⟨i, hi, Or.inl (allAtBase a i hi)⟩
  · obtain ⟨i, hi, localGap⟩ := comparableBranch law sound chain a
    exact ⟨i, hi, Or.inr ⟨x, y, localGap⟩⟩

theorem sameLength (law : Legal D) (full : TotalOnTruth D) (sound : Sound D ids C)
    (gap : Defect D (Joined ids C) n) :
    (∃ x, D.bits x = n ∧ D.valid x ∧ ∀ i ∈ ids, ¬ C i x) ∧
      ∀ i ∈ ids, Defect D (C i) n := by
  obtain ⟨x, len, truth, no⟩ := LocalOmission.reflect D _ law (joinedSound sound) n gap
  have misses : ∀ i ∈ ids, ¬ C i x := fun i hi cx => no ⟨i, hi, cx⟩
  refine ⟨⟨x, len, truth, misses⟩, ?_⟩
  intro i hi
  exact descend D (C i) law full n ⟨x, len, truth, misses i hi⟩

theorem terminalCommon (full : TotalOnTruth D) (truth : D.valid f)
    (terminal : ∀ x y, ¬ D.branch f x y) (P Q : F → Prop) (p : ¬ P f) (q : ¬ Q f) :
    AtVertex D P f ∧ AtVertex D Q f := by
  have base : D.base f := by
    apply Classical.byContradiction
    intro no
    obtain ⟨x, y, b⟩ := full f truth no
    exact terminal x y b
  exact ⟨Or.inl ⟨truth, base, p⟩, Or.inl ⟨truth, base, q⟩⟩

open LocalOmission.Node

def twoLeaf : Frame Node where
  bits := fun _ => 2
  rank := fun x => match x with | d => 1 | _ => 0
  valid := fun _ => True
  base := fun x => x = a ∨ x = b
  branch := fun f g h => f = d ∧ g = a ∧ h = b

def leaf (i : Bool) : Node := if i then b else a

def label (i : Bool) (x : Node) : Prop := x = leaf i

def accepts (i : Bool) (x : Node) (p : List Bool) : Prop := label i x ∧ p = []

theorem emptyProof (q : Nat → Nat) (i : Bool) (x : Node) :
    Short twoLeaf (accepts i) q x ↔ label i x := by
  constructor
  · rintro ⟨_, _, ok⟩
    exact ok.1
  · exact fun hx => ⟨[], Nat.zero_le _, hx, rfl⟩

theorem heightOne :
    Legal twoLeaf ∧ TotalOnTruth twoLeaf ∧
    (∀ i x p, accepts i x p → twoLeaf.valid x) ∧
    twoLeaf.branch d a b ∧
    (∀ f g h, twoLeaf.branch f g h →
      twoLeaf.rank f = 1 ∧ twoLeaf.rank g = 0 ∧ twoLeaf.rank h = 0 ∧
      twoLeaf.base g ∧ twoLeaf.base h) := by
  refine ⟨?_, ?_, fun _ _ _ _ => trivial, ⟨rfl, rfl, rfl⟩, ?_⟩
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, Nat.zero_lt_one, Nat.zero_lt_one, iff_of_true trivial ⟨trivial, trivial⟩⟩
  · intro x _ notBase
    cases x with
    | a => exact False.elim (notBase (Or.inl rfl))
    | b => exact False.elim (notBase (Or.inr rfl))
    | d => exact ⟨a, b, rfl, rfl, rfl⟩
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, Or.inl rfl, Or.inr rfl⟩

theorem oppositeLeaf (i : Bool) (x : Node) :
    AtVertex twoLeaf (label i) x ↔ x = leaf (!i) := by
  cases i <;> cases x <;>
    simp [AtVertex, AtBase, AtBranch, twoLeaf, label, leaf, and_assoc]

theorem noCommonVertex :
    twoLeaf.valid d ∧ ¬ Joined [false, true] label d ∧
    AtBranch twoLeaf (Joined [false, true] label) d a b ∧
    (∀ i ∈ [false, true], Defect twoLeaf (label i) 2) ∧
    ¬ ∃ x, AtVertex twoLeaf (label false) x ∧ AtVertex twoLeaf (label true) x := by
  have no : ¬ Joined [false, true] label d := by
    rintro ⟨i, _, ok⟩
    cases i <;> cases ok
  have both : AtBranch twoLeaf (Joined [false, true] label) d a b :=
    ⟨⟨rfl, rfl, rfl⟩, ⟨false, by simp, rfl⟩, ⟨true, by simp, rfl⟩, no⟩
  have gap : Defect twoLeaf (Joined [false, true] label) 2 :=
    (defectAtLength _ _ _).mpr ⟨d, rfl, Or.inr ⟨a, b, both⟩⟩
  have sound : Sound twoLeaf [false, true] label := fun _ _ _ _ => trivial
  refine ⟨trivial, no, both, (sameLength heightOne.1 heightOne.2.1 sound gap).2, ?_⟩
  rintro ⟨x, hx, hy⟩
  have eq := ((oppositeLeaf false x).mp hx).symm.trans ((oppositeLeaf true x).mp hy)
  cases eq

end UnionOmission

namespace PromiseOmission
open LocalOmission

variable {F : Type} (D : Frame F) (C N : F → Prop)

def Eligible (f : F) : Prop :=
  (D.valid f ∧ D.base f) ∨ ∃ g h, D.branch f g h ∧ C g ∧ C h

def Reported (n : Nat) : Prop :=
  ∃ f, D.bits f = n ∧ Eligible D C f ∧ N f

theorem defectAt (n : Nat) :
    Defect D C n ↔ ∃ f, D.bits f = n ∧ Eligible D C f ∧ ¬ C f := by
  constructor
  · rintro (⟨f, len, v, b, no⟩ | ⟨f, g, h, len, br, cg, ch, no⟩)
    · exact ⟨f, len, Or.inl ⟨v, b⟩, no⟩
    · exact ⟨f, len, Or.inr ⟨g, h, br, cg, ch⟩, no⟩
  · rintro ⟨f, len, (⟨v, b⟩ | ⟨g, h, br, cg, ch⟩), no⟩
    · exact Or.inl ⟨f, len, v, b, no⟩
    · exact Or.inr ⟨f, g, h, len, br, cg, ch, no⟩

theorem eligibleTruth (law : Legal D) (sound : ∀ f, C f → D.valid f)
    (f : F) (eligible : Eligible D C f) : D.valid f := by
  rcases eligible with ⟨v, _⟩ | ⟨g, h, br, cg, ch⟩
  · exact v
  · obtain ⟨_, _, _, _, truth⟩ := law f g h br
    exact truth.mpr ⟨sound g cg, sound h ch⟩

theorem truthPromise (law : Legal D) (sound : ∀ f, C f → D.valid f)
    (promise : ∀ f, D.valid f → (¬ C f ↔ N f)) (f : F) :
    (Eligible D C f ∧ ¬ C f) ↔ (Eligible D C f ∧ N f) := by
  have ok := fun e => promise f (eligibleTruth D C law sound f e)
  exact ⟨fun ⟨e, no⟩ => ⟨e, (ok e).mp no⟩, fun ⟨e, neg⟩ => ⟨e, (ok e).mpr neg⟩⟩

theorem shortWitnesses (law : Legal D) (R W : F → List Bool → Prop)
    (q p : Nat → Nat) (sound : ∀ f z, R f z → D.valid f)
    (promise : ∀ f, D.valid f → (¬ Short D R q f ↔ Short D W p f)) (n : Nat) :
    Defect D (Short D R q) n ↔ Reported D (Short D R q) (Short D W p) n := by
  have reliable : ∀ f, Short D R q f → D.valid f := by
    rintro f ⟨z, _, checked⟩
    exact sound f z checked
  have point := truthPromise D _ _ law reliable promise
  exact (defectAt D (Short D R q) n).trans
    ⟨fun ⟨f, len, d⟩ => ⟨f, len, (point f).mp d⟩,
     fun ⟨f, len, w⟩ => ⟨f, len, (point f).mpr w⟩⟩

def OneChildPromise : Prop :=
  ∀ f, D.valid f → (∃ g h, D.branch f g h ∧ (C g ∨ C h)) → (¬ C f ↔ N f)

theorem oneChild (law : Legal D) (sound : ∀ f, C f → D.valid f)
    (promise : OneChildPromise D C N) (f g h : F) (br : D.branch f g h) :
    (C g ∧ C h ∧ ¬ C f) ↔ (C g ∧ C h ∧ N f) := by
  have ok (cg : C g) (ch : C h) : ¬ C f ↔ N f :=
    promise f (eligibleTruth D C law sound f (Or.inr ⟨g, h, br, cg, ch⟩))
      ⟨g, h, br, Or.inl cg⟩
  exact ⟨fun ⟨cg, ch, no⟩ => ⟨cg, ch, (ok cg ch).mp no⟩,
         fun ⟨cg, ch, neg⟩ => ⟨cg, ch, (ok cg ch).mpr neg⟩⟩

def ExactAt (n : Nat) : Prop :=
  ∀ f, D.bits f = n → (C f ↔ D.valid f)

def DisjointAt (n : Nat) : Prop :=
  ¬ ∃ f, D.bits f = n ∧ C f ∧ N f

theorem pointwiseCriterion (n : Nat) :
    (∀ f, D.bits f = n → Eligible D C f → N f → ¬ C f) ↔
    ¬ ∃ f, D.bits f = n ∧ Eligible D C f ∧ C f ∧ N f := by
  constructor
  · rintro ok ⟨f, len, e, cf, neg⟩
    exact ok f len e neg cf
  · exact fun none f len e neg cf => none ⟨f, len, e, cf, neg⟩

theorem noDefect (law : Legal D) (full : TotalOnTruth D)
    (sound : ∀ f, C f → D.valid f) (n : Nat) :
    ¬ Defect D C n ↔ ExactAt D C n := by
  constructor
  · intro none f len
    refine ⟨sound f, fun v => Classical.byContradiction fun no => ?_⟩
    exact none (descend D C law full n ⟨f, len, v, no⟩)
  · intro all gap
    obtain ⟨f, len, v, no⟩ := reflect D C law sound n gap
    exact no ((all f len).mpr v)

theorem eligibleWhenExact (law : Legal D) (full : TotalOnTruth D)
    (n : Nat) (all : ExactAt D C n) (f : F) (len : D.bits f = n) (v : D.valid f) :
    Eligible D C f := by
  by_cases b : D.base f
  · exact Or.inl ⟨v, b⟩
  obtain ⟨g, h, br⟩ := full f v b
  obtain ⟨lg, lh, _, _, truth⟩ := law f g h br
  obtain ⟨vg, vh⟩ := truth.mp v
  exact Or.inr ⟨g, h, br, (all g (lg.trans len)).mpr vg, (all h (lh.trans len)).mpr vh⟩

theorem lengthCriterion (law : Legal D) (full : TotalOnTruth D)
    (sound : ∀ f, C f → D.valid f) (n : Nat) :
    (Reported D C N n → Defect D C n) ↔ (ExactAt D C n → DisjointAt D C N n) := by
  have empty := noDefect D C law full sound n
  constructor
  · rintro ok all ⟨f, len, cf, neg⟩
    have e := eligibleWhenExact D C law full n all f len (sound f cf)
    exact (empty.mpr all) (ok ⟨f, len, e, neg⟩)
  · rintro disjoint ⟨f, len, e, neg⟩
    apply Classical.byContradiction
    intro none
    have all := empty.mp none
    exact disjoint all ⟨f, len, (all f len).mpr (eligibleTruth D C law sound f e), neg⟩

theorem existenceCriterion (law : Legal D) (full : TotalOnTruth D)
    (sound : ∀ f, C f → D.valid f) (n : Nat) :
    (Defect D C n ↔ Reported D C N n) ↔
    ((ExactAt D C n → DisjointAt D C N n) ∧ (Defect D C n → Reported D C N n)) := by
  have criterion := lengthCriterion D C N law full sound n
  exact ⟨fun both => ⟨criterion.mp both.mpr, both.mp⟩,
         fun ⟨safe, complete⟩ => ⟨complete, criterion.mpr safe⟩⟩

def UniqueSplit (f : F) : Prop :=
  ∃ g h, D.branch f g h ∧ ∀ u v, D.branch f u v → u = g ∧ v = h

inductive Six where
  | lower | upper | a1 | a2 | a3 | a4
open Six

def table (n : Nat) : Frame Six where
  bits := fun _ => n
  rank := fun x => match x with | lower => 1 | upper => 2 | _ => 0
  valid := fun _ => True
  base := fun x => match x with | lower | upper => False | _ => True
  branch := fun x y z =>
    (x = lower ∧ ((y = a1 ∧ z = a2) ∨ (y = a3 ∧ z = a4))) ∨
    (x = upper ∧ y = lower ∧ z = a1)

theorem uniqueOmission (n : Nat) :
    Legal (table n) ∧ TotalOnTruth (table n) ∧
    (∀ x, (table n).base x → (table n).valid x) ∧
    (∀ x, UniqueSplit (table n) x ↔ x = upper) ∧
    (∀ x, (table n).valid x → UniqueSplit (table n) x → (¬ (table n).base x ↔ x = upper)) ∧
    Defect (table n) (table n).base n ∧
    ¬ Reported (table n) (table n).base (fun x => x = upper) n := by
  have only : ∀ x, UniqueSplit (table n) x ↔ x = upper := by
    intro x
    constructor
    · rintro ⟨g, h, (⟨rfl, _⟩ | ⟨eq, _⟩), uniq⟩
      · have first := (uniq a1 a2 (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)).1
        have second := (uniq a3 a4 (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)).1
        cases first.trans second.symm
      · exact eq
    · rintro rfl
      refine ⟨lower, a1, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
      rintro u v (⟨eq, _⟩ | ⟨_, pair⟩)
      · cases eq
      · exact pair
  refine ⟨?_, ?_, fun _ _ => trivial, only, ?_, ?_, ?_⟩
  · rintro x y z (⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨rfl, rfl, Nat.zero_lt_one, Nat.zero_lt_one, iff_of_true trivial ⟨trivial, trivial⟩⟩
    · exact ⟨rfl, rfl, Nat.zero_lt_one, Nat.zero_lt_one, iff_of_true trivial ⟨trivial, trivial⟩⟩
    · exact ⟨rfl, rfl, Nat.lt_succ_self 1, Nat.zero_lt_succ 1, iff_of_true trivial ⟨trivial, trivial⟩⟩
  · intro x _ nonbase
    cases x
    · exact ⟨a1, a2, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨lower, a1, Or.inr ⟨rfl, rfl, rfl⟩⟩
    all_goals exact (nonbase trivial).elim
  · intro x _ uniq
    obtain rfl := (only x).mp uniq
    exact iff_of_true (fun h => h) rfl
  · exact Or.inr ⟨lower, a1, a2, rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
      trivial, trivial, fun h => h⟩
  · rintro ⟨x, _, (⟨_, b⟩ | ⟨g, h, br, cg, _⟩), rfl⟩
    · exact b
    · rcases br with ⟨eq, _⟩ | ⟨_, rfl, _⟩
      · cases eq
      · exact cg

end PromiseOmission

namespace RootOmission
open LocalOmission UnionOmission

variable {F : Type}

inductive Reach (K : F → F → F → Prop) (root : F) : F → Prop where
  | here : Reach K root root
  | left {x y z : F} : Reach K root x → K x y z → Reach K root y
  | right {x y z : F} : Reach K root x → K x y z → Reach K root z

def Covers (D : Frame F) (K : F → F → F → Prop) : Prop :=
  ∀ x, D.valid x → ¬ D.base x → ∃ y z, K x y z

def Preserves (K : F → F → F → Prop) (C : F → Prop) : Prop :=
  ∀ x y z, K x y z → C x → C y ∧ C z

def ReachableDefect (D : Frame F) (K : F → F → F → Prop) (C : F → Prop) (root : F) : Prop :=
  ∃ x, Reach K root x ∧ AtVertex D C x

variable {D : Frame F} {K : F → F → F → Prop} {C : F → Prop} {root x : F}

theorem reachableTruth (law : Legal D) (kept : ∀ f g h, K f g h → D.branch f g h)
    (truth : D.valid root) (path : Reach K root x) :
    D.bits x = D.bits root ∧ D.valid x := by
  induction path with
  | here => exact ⟨rfl, truth⟩
  | left _ pair ih =>
    obtain ⟨len, _, _, _, v⟩ := law _ _ _ (kept _ _ _ pair)
    exact ⟨len.trans ih.1, (v.mp ih.2).1⟩
  | right _ pair ih =>
    obtain ⟨_, len, _, _, v⟩ := law _ _ _ (kept _ _ _ pair)
    exact ⟨len.trans ih.1, (v.mp ih.2).2⟩

theorem rootDescent (law : Legal D) (kept : ∀ f g h, K f g h → D.branch f g h)
    (full : Covers D K) (truth : D.valid root) (missing : ¬ C root) :
    ReachableDefect D K C root := by
  suffices ∀ r f, D.rank f = r → Reach K root f → ¬ C f → ReachableDefect D K C root from
    this _ root rfl .here missing
  intro r
  induction r using Nat.strongRecOn with
  | ind r prev =>
    intro f rank path no
    have v := (reachableTruth law kept truth path).2
    by_cases base : D.base f
    · exact ⟨f, path, Or.inl ⟨v, base, no⟩⟩
    obtain ⟨g, h, pair⟩ := full f v base
    have br := kept f g h pair
    obtain ⟨_, _, rg, rh, _⟩ := law f g h br
    by_cases cg : C g
    · by_cases ch : C h
      · exact ⟨f, path, Or.inr ⟨g, h, br, cg, ch, no⟩⟩
      · exact prev _ (rank ▸ rh) h rfl (.right path pair) ch
    · exact prev _ (rank ▸ rg) g rfl (.left path pair) cg

theorem along (step : Preserves K C) (path : Reach K root x) (cert : C root) : C x := by
  induction path with
  | here => exact cert
  | left _ pair ih => exact (step _ _ _ pair ih).1
  | right _ pair ih => exact (step _ _ _ pair ih).2

theorem rootMissing (step : Preserves K C) (gap : ReachableDefect D K C root) :
    ¬ C root := by
  obtain ⟨f, path, defect⟩ := gap
  intro cert
  have cf := along step path cert
  rcases defect with ⟨_, _, no⟩ | ⟨_, _, _, _, _, no⟩
  · exact no cf
  · exact no cf

theorem retainedCriterion (law : Legal D) (kept : ∀ f g h, K f g h → D.branch f g h)
    (full : Covers D K) (step : Preserves K C) (truth : D.valid root) :
    ¬ C root ↔ ReachableDefect D K C root :=
  ⟨rootDescent law kept full truth, rootMissing step⟩

theorem allEdges (law : Legal D) (full : TotalOnTruth D)
    (step : Preserves D.branch C) (truth : D.valid root) :
    ¬ C root ↔ ReachableDefect D D.branch C root :=
  retainedCriterion law (fun _ _ _ br => br) full step truth

def PreservingPair (D : Frame F) (C : F → Prop) (f g h : F) : Prop :=
  D.branch f g h ∧ (C f → C g ∧ C h)

theorem preservingPairs (law : Legal D)
    (available : ∀ f, D.valid f → ¬ D.base f →
      ∃ g h, D.branch f g h ∧ (C f → C g ∧ C h)) (truth : D.valid root) :
    ¬ C root ↔ ReachableDefect D (PreservingPair D C) C root :=
  retainedCriterion law (fun _ _ _ pair => pair.1) available (fun _ _ _ pair => pair.2) truth

inductive Five where
  | t1 | t2 | t3 | t4 | t5
open Five

def table (n : Nat) : Frame Five where
  bits := fun _ => n
  rank := fun f => match f with | t1 => 2 | t2 => 1 | _ => 0
  valid := fun _ => True
  base := fun f => f ≠ t1 ∧ f ≠ t2
  branch := fun f g h =>
    (f = t1 ∧ g = t2 ∧ h = t3) ∨ (f = t2 ∧ g = t4 ∧ h = t5)

def accept (f : Five) (p : List Bool) : Prop := f ≠ t2 ∧ p = [false]

def certified (n : Nat) : Five → Prop := Short (table n) accept (fun _ => 1)

theorem fiveVertices (n : Nat) :
    Legal (table n) ∧ TotalOnTruth (table n) ∧
    (∀ f p, accept f p → (table n).valid f) ∧
    (∀ f, (∀ g h, ¬ (table n).branch f g h) → certified n f) ∧
    (table n).valid t1 ∧ certified n t1 ∧
    Reach (table n).branch t1 t2 ∧ AtVertex (table n) (certified n) t2 ∧
    ¬ Preserves (table n).branch (certified n) := by
  have yes : ∀ f, f ≠ t2 → certified n f :=
    fun _ ne => ⟨[false], Nat.le_refl 1, ne, rfl⟩
  have no : ¬ certified n t2 := by
    rintro ⟨_, _, ne, _⟩
    exact ne rfl
  have top : (table n).branch t1 t2 t3 := Or.inl ⟨rfl, rfl, rfl⟩
  have below : (table n).branch t2 t4 t5 := Or.inr ⟨rfl, rfl, rfl⟩
  have rootCert := yes t1 (by intro eq; cases eq)
  refine ⟨?_, ?_, fun _ _ _ => trivial, ?_, trivial, rootCert,
    .left .here top, Or.inr ⟨t4, t5, below, ?_, ?_, no⟩, ?_⟩
  · rintro f g h (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨rfl, rfl, Nat.lt_succ_self 1, Nat.zero_lt_succ 1, iff_of_true trivial ⟨trivial, trivial⟩⟩
    · exact ⟨rfl, rfl, Nat.zero_lt_one, Nat.zero_lt_one, iff_of_true trivial ⟨trivial, trivial⟩⟩
  · intro f _ nb
    cases f
    · exact ⟨t2, t3, top⟩
    · exact ⟨t4, t5, below⟩
    all_goals
      apply False.elim
      apply nb
      constructor <;> intro eq <;> cases eq
  · intro f leaf
    apply yes
    rintro rfl
    exact leaf _ _ below
  · exact yes t4 (by intro eq; cases eq)
  · exact yes t5 (by intro eq; cases eq)
  · exact fun step => no (step _ _ _ top rootCert).1

end RootOmission
