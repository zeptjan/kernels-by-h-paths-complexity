import Exact
namespace Exact.Uniform
open Logic Survival
open Bridge (Reach Base)
open Exact.P (u z)
set_option maxHeartbeats 1500000
inductive N (n : Nat) where
 | pin (i : P n) | y (i : P n) | c (i : P n) | d (i : P n) | sink | r
open N
variable {C : Type} {n : Nat} {H : C → C → Prop}
structure Turns (H : C → C → Prop) where
 a : C
 m : C
 b : C
 aa : H a a
 am : H a m
 mb : H m b
 bb : H b b
 ban : ¬ H a b
variable (h : Turns H) (t : T)
inductive E : N n → N n → C → Prop where
 | py : E (pin i) (y i) h.a
 | ys : E (y i) sink h.b
 | yc : E (y i) (c i) h.m
 | cd : E (c i) (d i) h.b
 | dy : E (d i) (y i) h.b
 | cp : H h.b h.a → E (c i) (pin i) h.a
 | sw : ¬ H h.b h.a → J t i j → E (d i) (pin j) h.b
 | rw : H h.b h.a → J t i j → E (d i) (c j) h.a

abbrev A := @E C n H h t
theorem bare : Base (A (n:=n) h t) r sink where
 sep := by simp
 freshIn := by intro i f e; cases e
 freshOut := by intro i f e; cases e
 sink := by intro i f e; cases e

def State (i : P n) (vs : List (N n)) (f : C) : N n → Prop
 | pin j => i=j ∨ (J t i j ∧ ((H h.b h.a ∧ c j ∈ vs ∧ H h.a f) ∨ (¬ H h.b h.a ∧ H h.b f)))
 | y j => H h.a f ∧ ((i=j ∧ pin i ∈ vs) ∨ c j ∈ vs)
 | c j => (i=j ∧ pin i ∈ vs ∧ y i ∈ vs) ∨ (J t i j ∧ H h.a f)
 | d j => i=j ∧ y i ∈ vs
 | _ => False

theorem head {i j : N n} {f vs} (g : Prefix (A h t) H i j f vs) : j ∈ vs := by
  cases g <;> simp

theorem inv {i : P n} {j f vs} (g : Prefix (A h t) H (pin i) j f vs) :
    State h t i vs f j := by
  have ban := h.ban
  induction g with
  | start => simp [State]
  | step prev e turn ne ih =>
    have pres := head h t prev
    cases e <;> simp [State] at * <;> grind

theorem noSink (i : P n) : ¬ Reach (A h t) H (pin i) sink := by
  rintro ⟨_,_,_,g,e,_⟩
  have s := inv h t g
  cases e
  exact h.ban s.1

theorem wire (i j : P n) : Reach (A h t) H (pin i) (pin j) ↔ J t i j := by
  constructor
  · rintro ⟨_,_,_,g,e,ne⟩
    have s := inv h t g
    cases e <;> simp [State] at s <;> grind
  · intro w
    have ne : i ≠ j := by rintro rfl; exact simple t i w
    by_cases rev : H h.b h.a
    · refine ⟨_,_,_, .step (.step (.step (.step (.start _) .py h.am ?_)
        .yc h.mb ?_) .cd rev ?_) (.rw rev w) h.aa ?_,.cp rev,?_⟩ <;> simp [Ne.symm ne]
    · refine ⟨_,_,_,.step (.step (.step (.start _) .py h.am ?_) .yc h.mb ?_)
        .cd h.bb ?_,.sw rev w,?_⟩ <;> simp [Ne.symm ne]

theorem guards (j : N n) (ns : j ≠ sink) (nr : j ≠ r) (np : ∀ i, j ≠ pin i) :
    Reach (A h t) H j sink := by
  cases j with
  | pin i => exact (np i rfl).elim
  | r => contradiction
  | sink => contradiction
  | y i => exact ⟨_,_,_,.start _,.ys,by simp⟩
  | d i => exact ⟨_,_,_,.step (.start _) .dy h.bb (by simp),.ys,by simp⟩
  | c i => exact ⟨_,_,_,.step (.step (.start _) .cd h.bb (by simp)) .dy h.bb (by simp),
      .ys,by simp⟩

noncomputable def graph (e : Bool) : N n → N n → C → Prop := by
  classical
  exact if H h.b h.a then
     Bridge.R (A h t) (pin (u true)) (c (u true)) r sink h.a h.b (if e then h.b else h.a)
    else Bridge.LS (A h t) (pin (u true)) r sink h.a (if e then h.a else h.b)

theorem edit (i j : N n) :
    (Reach (graph h t true) H i j ↔ Reach (graph h t false) H i j ∨
      (i=pin (u true) ∧ j=sink)) ∧
    ¬ Reach (graph (n:=n) h t false) H (pin (u true)) sink := by
  by_cases rev : H h.b h.a
  · simp only [graph,if_pos rev,if_true,Bool.false_eq_true,if_false]
    apply Bridge.editR (bare h t) (by simp) (by simp) (by simp) (by simp) _ h.bb h.ban
      (noSink h t _) i j
    intro i k a; cases a <;> grind
  · simp only [graph,if_neg rev,if_true,Bool.false_eq_true,if_false]
    apply Bridge.editLS (bare h t) (by simp) (by simp) _ h.aa h.ban (noSink h t _) i j
    intro i k a; cases a <;> grind

theorem after (i j : N n) (ne : j ≠ r) :
    Reach (graph h t false) H i j ↔ Reach (A h t) H i j ∨ (i=r ∧ j=sink) := by
  by_cases rev : H h.b h.a
  · simp only [graph,if_pos rev,Bool.false_eq_true,if_false]
    rw [Bridge.literalR (bare h t) (by simp) (by simp) (by simp) (by simp)]
    simp [viaR,ne,h.ban]
  · simp only [graph,if_neg rev,Bool.false_eq_true,if_false]
    rw [Bridge.literalLS (bare h t) (by simp) (by simp)]
    simp [viaLS,ne,h.ban]

theorem noExit (e : Bool) (j : N n) : ¬ Reach (graph h t e) H sink j := by
  have no : ∀ k f, ¬ graph (n:=n) h t e sink k f := by
    intro k f
    have out := (bare (n:=n) h t).sink k f
    unfold graph
    split <;> simp [Bridge.R,Bridge.LS,Bridge.add,out]
  have pre : ∀ {i f vs}, Prefix (graph (n:=n) h t e) H sink i f vs → i = sink := by
    intro i f vs g
    induction g with
    | start => rfl
    | step _ a _ _ ih => subst_vars; exact (no _ _ a).elim
  rintro ⟨_,_,_,g,a,_⟩
  rw [pre g] at a
  exact no _ _ a

theorem ports (e : Bool) :
    Interface (Reach (graph (n:=n) h t e) H) sink pin (J t) (Q e) where
  sink := noExit h t e
  distinct := by simp
  guard := by
    intro j ns np
    have aux : Reach (graph h t false) H j sink := by
      rw [after _ _ _ _ (by simp)]
      by_cases m : j=r
      · exact .inr ⟨m,rfl⟩
      · exact .inl (guards h t j ns m np)
    cases e
    · exact aux
    · exact (edit h t _ _).1.mpr (.inl aux)
  wires := by
    intro i j
    have off := after h t (pin i) (pin j) (by simp)
    cases e <;> simp [ (edit h t (pin i) (pin j)).1,off,wire]
  inputs := by
    intro i
    have off := after h t (pin i) sink (by simp)
    cases e <;> simp [(edit h t (pin i) sink).1,off,noSink,Q]

theorem concrete {a b : Nat} (ba : b ≤ a) (ha : a < 2^n) (e : Bool) :
    (listing (n:=n) sink pin a b e).Nodup ∧
    (listing (n:=n) sink pin a b e).length = (if e then a else b) ∧
    ∀ K, Kernel (Reach (graph (n:=n) h (pair a b) e) H) K ↔
      K ∈ listing sink pin a b e :=
  count ba ha (ports _ _ e) (by simp)

theorem filter {a b : Nat} (ba : b ≤ a) (ha : a < 2^n) (K : N n → Prop) :
    Kernel (Reach (graph h (pair a b) false) H) K ↔
    Kernel (Reach (graph h (pair a b) true) H) K ∧ K (pin (z true (Fin.last n))) :=
  nested ba ha (ports h _ true) (ports h _ false) (by simp) K

inductive Pos (G : C → C → Prop) : C → C → Prop where
 | one {x y : C} : G x y → Pos G x y
 | cons {x y z : C} : G x y → Pos G y z → Pos G x z

theorem first {i j : C} (g : Pos H i j) : ∃ k, H i k := by
  cases g <;> exact ⟨_,by assumption⟩

-- Only the cyclicity of the destination is needed here.
theorem alternatives {i j : C} (path : Pos H i j) (cyc : Pos H j j) (miss : ¬ H i j) :
    (∃ a d, ¬ H a a ∧ H a d) ∨ Nonempty (Turns H) := by
  by_cases k : ∃ a d, ¬ H a a ∧ H a d
  · exact .inl k
  right
  have loop (a d) (w : H a d) : H a a := Classical.byContradiction
    (fun l => k ⟨a,d,l,w⟩)
  obtain ⟨d,hj⟩ := first cyc
  have bj := loop j d hj
  suffices aux : ∀ x, Pos H x j → ¬ H x j → Nonempty (Turns H) from aux i path miss
  intro x p
  generalize eq : j = z at p
  induction p with
  | one e => subst_vars; exact fun no => (no e).elim
  | @cons a m b am _ ih =>
    subst b
    intro no
    by_cases mb : H m j
    · exact ⟨⟨a,m,j,loop a m am,am,mb,bj,no⟩⟩
    exact ih rfl mb
end Exact.Uniform

