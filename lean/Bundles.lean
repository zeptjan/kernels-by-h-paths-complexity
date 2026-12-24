import Paths
namespace Bundles
open Paths
variable {C : Type} {H : C → C → Prop}

def live (H : C → C → Prop) (A : C → Prop) :=
    (∃ x y, A x ∧ H y x) ∧ (∃ u v, A u ∧ H u v)
def D (H : C → C → Prop) (A B : C → Prop) :=
    ∃ x y, A x ∧ B y ∧ H x y

/-- Empty bundles are isolated. They do not affect the gap test. -/
theorem ends {A B} (w : TC (D H) A B) :
    (∃ u v, A u ∧ H u v) ∧ (∃ x y, B x ∧ H y x) := by
  induction w with
  | edge h =>
    obtain ⟨u,v,x,y,e⟩ := h
    exact ⟨⟨u,v,x,e⟩,⟨v,u,y,e⟩⟩
  | cons h _ ih =>
    obtain ⟨u,v,x,_,e⟩ := h
    exact ⟨⟨u,v,x,e⟩,ih.2⟩

theorem via_full {A B} (a : live H A) (b : live H B) : TC (D H) A B := by
  obtain ⟨u,v,m,h⟩ := a.2
  obtain ⟨x,y,n,k⟩ := b.1
  exact TC.cons (b:=fun _ => True) ⟨u,v,m,trivial,h⟩ (.edge ⟨y,x,trivial,n,k⟩)

theorem live_iff {A} : live H A ↔ TC (D H) A A :=
  ⟨fun h => via_full h h,fun w => ⟨(ends w).2,(ends w).1⟩⟩

def pair (a b x : C) := x = a ∨ x = b
theorem pair_test :
    Safe (D H) ↔ ∀ a b c d, live H (pair a b) → live H (pair c d) →
        D H (pair a b) (pair c d) := by
  constructor
  · exact fun f _ _ _ _ h k => f (live_iff.mp h) (live_iff.mp k) (via_full h k)
  · intro test A B u v _
    obtain ⟨⟨a,x,m,e⟩,⟨b,y,n,f⟩⟩ := live_iff.mpr u
    obtain ⟨⟨c,z,p,g⟩,⟨d,t,q,h⟩⟩ := live_iff.mpr v
    obtain ⟨i,j,r,s,k⟩ := test a b c d
      ⟨⟨a,x,.inl rfl,e⟩,⟨b,y,.inr rfl,f⟩⟩ ⟨⟨c,z,.inl rfl,g⟩,⟨d,t,.inr rfl,h⟩⟩
    exact ⟨i,j,by unfold pair at r; grind,by unfold pair at s; grind,k⟩

theorem reflexive_case (loop : ∀ x, H x x) :
    Safe (D H) ↔ ∀ x y, H x y := by
  constructor
  · intro s x y
    have single (v : C) : live H (pair v v) :=
      ⟨⟨v,v,.inl rfl,loop v⟩,⟨v,v,.inl rfl,loop v⟩⟩
    obtain ⟨i,j,r,t,e⟩ := pair_test.mp s x x y y (single x) (single y)
    unfold pair at *
    grind
  · intro full A B a b _
    obtain ⟨x,_,m,_⟩ := (ends a).1
    obtain ⟨y,_,n,_⟩ := (ends b).1
    exact ⟨x,y,m,n,full x y⟩
end Bundles
