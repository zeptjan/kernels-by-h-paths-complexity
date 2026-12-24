import Uniform
namespace Exact
open Logic
open Bridge (Reach)
set_option maxHeartbeats 2000000
variable {C : Type} {H : C → C → Prop} {n : Nat}
def pins (n : Nat) : List (P n) :=
  (List.finRange n).map P.x ++ (List.finRange n).map P.y ++
  [P.one true,P.one false,P.u true,P.u false,P.v true,P.v false,P.w true,P.w false] ++
  (List.finRange n).map (P.mid true) ++ (List.finRange n).map (P.mid false) ++
  (List.finRange (n+1)).map (P.z true) ++ (List.finRange (n+1)).map (P.z false)
theorem cover (i : P n) : i ∈ pins n := by
  cases i <;> simp [pins] <;> grind
theorem size (n : Nat) : (pins n).length = 6*n+10 := by simp [pins]; omega

def Sound {V : Type} (G : Bool → V → V → C → Prop) (s : V) :=
  ∀ e i j f, G e i j f → i ≠ j ∧ i ≠ s ∧ ∀ g, G e i j g → f = g

def Recolor {V : Type} (G : Bool → V → V → C → Prop) :=
  ∃ p q a b, a ≠ b ∧ G true p q a ∧ G false p q b ∧
    ∀ i j f, (i ≠ p ∨ j ≠ q) → (G true i j f ↔ G false i j f)

namespace Literal
open Node
variable {α δ : C}
theorem clean (t : T) (a d : C) :
    Sound (graph (n:=n) t a d) sink := by
  intro e i j f g
  simp only [graph,Bridge.LS,Bridge.add] at *
  rcases g with g|⟨⟨rfl,rfl⟩,rfl⟩|⟨rfl,rfl,rfl⟩
  · cases i <;> cases j <;> simp [base] at *
    rename_i i j
    have z := simple t i
    grind
  · simp [base]
  · simp [base]

theorem swap (t : T) (ban : ¬ H α α) (yes : H α δ) :
    Recolor (graph (n:=n) t α δ) := by
  refine ⟨relay,sink,δ,α,by grind,?_,?_,?_⟩ <;>
    simp [graph,Bridge.LS,Bridge.add] <;> grind
end Literal
namespace Uniform
open N
variable (h : Turns H) (t : T)
theorem safe {i j : N n} {f} (a : A h t i j f) :
    i ≠ j ∧ i ≠ sink ∧ i ≠ r ∧ j ≠ r ∧ ∀ g, A h t i j g → f = g := by
  cases a <;> simp <;> intro g k <;> cases k <;> rfl

theorem clean : Sound (graph (n:=n) h t) sink := by
  intro e i j f g
  by_cases rev : H h.b h.a
  · simp only [graph,if_pos rev,Bridge.R,Bridge.add] at *
    rcases g with a|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl⟩|⟨rfl,rfl,rfl⟩
    · have z := safe h t a; grind
    all_goals simp [(bare h t).freshIn,(bare h t).freshOut]
  · simp only [graph,if_neg rev,Bridge.LS,Bridge.add] at *
    rcases g with a|⟨⟨rfl,rfl⟩,rfl⟩|⟨rfl,rfl,rfl⟩
    · have z := safe h t a; grind
    all_goals simp [(bare h t).freshIn,(bare h t).freshOut]

theorem swap : Recolor (graph (n:=n) h t) := by
  have ne : h.a ≠ h.b := by have := h.aa; have := h.ban; grind
  by_cases rev : H h.b h.a
  · refine ⟨pin (P.u true),r,h.b,h.a,Ne.symm ne,?_,?_,?_⟩ <;>
      simp [graph,rev,Bridge.R,Bridge.add] <;> grind
  · refine ⟨r,sink,h.a,h.b,ne,?_,?_,?_⟩ <;>
      simp [graph,rev,Bridge.LS,Bridge.add] <;> grind
end Uniform

def Sparse {V : Type} (G : Bool → V → V → C → Prop) :=
  ∀ i, ∃ l : List V, l.length ≤ 4 ∧ ∀ e j f, G e i j f → j ∈ l

theorem small (t : T) (i : P n) : (row t i).length ≤ 2 := by
  cases i with
  | z d i => rcases i with ⟨_|i,h⟩ <;> simp [row] <;> split <;> simp
  | mid d i => simp [row]; split <;> simp
  | _ => simp [row]

open Literal.Node in
theorem literalSparse (t : T) (a d : C) :
    Sparse (Literal.graph (n:=n) t a d) := by
  intro i
  cases i with
  | pin k =>
    refine ⟨relay :: (row t k).map pin,by simp; have := small t k; omega,?_⟩
    intro e j f g
    cases j <;> simp [Literal.graph,Bridge.LS,Bridge.add,Literal.base,J] at * <;> grind
  | relay => exact ⟨[sink],by simp,by simp [Literal.graph,Bridge.LS,Bridge.add,Literal.base]⟩
  | sink => exact ⟨[],by simp,by simp [Literal.graph,Bridge.LS,Bridge.add,Literal.base]⟩

namespace Uniform
open N
variable (h : Turns H) (t : T)
noncomputable def targets : N n → List (N n) := by
  classical
  exact fun i => match i with
  | pin k => [y k,r]
  | y k => [c k,sink]
  | c k => [pin k,d k,r]
  | d k => y k :: (row t k).map (if H h.b h.a then c else pin)
  | sink => []
  | r => [sink]
theorem sparse : Sparse (graph (n:=n) h t) := by
  intro i
  refine ⟨targets h t i,?_,?_⟩
  · cases i <;> simp [targets]
    rename_i k
    have := small t k; omega
  · intro e j f g
    unfold graph at g
    split at g
    · simp only [Bridge.R,Bridge.add] at g
      rcases g with a|⟨(⟨rfl,_⟩|⟨rfl,_⟩),rfl⟩|⟨rfl,rfl,_⟩
      · cases a <;> simp_all [targets,J]
      all_goals simp [targets]
    · simp only [Bridge.LS,Bridge.add] at g
      rcases g with a|⟨⟨rfl,_⟩,rfl⟩|⟨rfl,rfl,_⟩
      · cases a <;> simp_all [targets,J]
      all_goals simp [targets]
end Uniform

def Realizes (H : C → C → Prop) (n a b : Nat) :=
  ∃ (V : Type) (vs : List V) (G : Bool → V → V → C → Prop) (p s : V),
    (∀ i, i ∈ vs) ∧ vs.length ≤ 24*n+42 ∧ Sparse G ∧ Sound G s ∧ Recolor G ∧
    (∀ i j, Reach (G true) H i j ↔ Reach (G false) H i j ∨ (i=p ∧ j=s)) ∧
    ¬ Reach (G false) H p s ∧
    (∀ e : Bool, ∃ l : List (V → Prop), l.Nodup ∧ l.length = (if e then a else b) ∧
      ∀ K, Kernel (Reach (G e) H) K ↔ K ∈ l) ∧
    ∀ K, Kernel (Reach (G false) H) K → Kernel (Reach (G true) H) K

open Literal.Node Uniform.N in
theorem allGaps {i j : C} (path : Uniform.Pos H i j) (cyc : Uniform.Pos H j j)
    (miss : ¬ H i j) {a b : Nat} (ba : b ≤ a) (ha : a < 2^n) : Realizes H n a b := by
  rcases Uniform.alternatives path cyc miss with ⟨α,δ,ban,yes⟩ | h0
  · let t := pair a b
    refine ⟨Literal.Node n,Literal.Node.sink :: relay :: (pins n).map Literal.Node.pin,
      Literal.graph t α δ,Literal.Node.pin (P.u true),Literal.Node.sink,
      ?_,?_,literalSparse t α δ,Literal.clean t α δ,Literal.swap t ban yes,
      fun l m => (Literal.edit t ban yes l m).1,
      (Literal.edit (n:=n) t ban yes relay relay).2,
      fun e => ⟨_,Literal.concrete ba ha ban yes e⟩,
      fun k g => ((Literal.filter ba ha ban yes k).mp g).1⟩
    · intro v; cases v <;> simp [cover]
    · simp [size]; omega
  · obtain ⟨h⟩ := h0
    let t := pair a b
    refine ⟨Uniform.N n,Uniform.N.sink :: r :: ((pins n).map Uniform.N.pin ++
      (pins n).map y ++ (pins n).map c ++ (pins n).map d),Uniform.graph h t,
      Uniform.N.pin (P.u true),Uniform.N.sink,?_,?_,Uniform.sparse h t,Uniform.clean h t,
      Uniform.swap h t,fun l m => (Uniform.edit h t l m).1,
      (Uniform.edit (n:=n) h t r r).2,fun e => ⟨_,Uniform.concrete h ba ha e⟩,
      fun k g => ((Uniform.filter h ba ha k).mp g).1⟩
    · intro v; cases v <;> simp [cover]
    · simp [size]; omega
theorem logarithmic {i j : C} (path : Uniform.Pos H i j) (cyc : Uniform.Pos H j j)
    (miss : ¬ H i j) {a b : Nat} (ba : b ≤ a) :
    Realizes H (a.log2+1) a b :=
  allGaps path cyc miss ba Nat.lt_log2_self
end Exact

