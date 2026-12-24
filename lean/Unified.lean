import Chains
import Ports
namespace Unified
open Chains Ports Ports.V
variable {U C I : Type}
abbrev X (U C : Type) := Sum (List C) (N U C)
def atPrefix (x : U) : List C → X U C
 | [] => .inr (.base x)
 | f::r => .inl (f::r)
inductive Move (x : U) (F : U → U → List C → Prop) : X U C → X U C → C → Prop where
 | pre : Move x F (.inl (f::r)) (atPrefix x r) f
 | inside : Edge F u v col → Move x F (.inr u) (.inr v) col

variable (g : Spec I (X U C) C) (w : Data C g.H)
structure Job where
 active : I → Prop
 graph : I → U → U → Prop
 start : I → U
 leftEnd : I → U
 rightStart : I → U
 goal : I → U
 f : C
 rest : List C
 valid : Run g.H (if g.mode = Mode.R then g.b else g.a) (f::rest) w.a
 entry : ∀ i x c, g.enter i x c ↔ active i ∧ x = atPrefix (start i) rest ∧ c = f
 body : ∀ i x y c, g.inner i x y c ↔
   Move (start i) (W w (graph i) (leftEnd i) (rightStart i)) x y c
 out : ∀ i x c, g.finish i x c ↔ x = .inr (.base (goal i)) ∧ c = w.b

variable {g w} (j : Job g w)
def linked (i : I) := j.active i ∧ ∃ p q, Linkage.Route (j.graph i) (j.start i) p (j.leftEnd i) ∧
    Linkage.Route (j.graph i) (j.rightStart i) q (j.goal i) ∧ (p++q).Nodup
abbrev F (i : I) := W w (j.graph i) (j.leftEnd i) (j.rightStart i)
def logV (i : I) (l : List (N U C)) : List (V I (X U C)) := l.map (fun u => q i (.inr u)) ++ [s]
variable {i : I} {u : N U C} {h k : C} {r : List C} {ls : List (V I (X U C))}
theorem log_mem {l : List (N U C)} : q i (Sum.inr (α:=List C) u) ∈ logV i l ↔ u ∈ l := by
  simp [logV]
theorem read (p : Local g i h (.inr u) ls) :
    ∃ l, Raw g.H (F j i) (j.goal i) w.b h u l ∧ ls = logV i l := by
  induction ls generalizing u h with
  | nil => cases p
  | cons _ _ ih =>
    cases p with
    | done e ok =>
      obtain ⟨a,b⟩ := (j.out _ _ _).mp e
      cases a; subst_vars
      exact ⟨_,.endp ok,rfl⟩
    | more e ok n t =>
      have m := (j.body _ _ _ _).mp e
      cases m with
      | inside a =>
        obtain ⟨l,v,rfl⟩ := ih t
        exact ⟨_,.step a ok ((not_congr log_mem).mp n) v,rfl⟩

theorem writeLocal {l} (p : Raw g.H (F j i) (j.goal i) w.b h u l) :
    Local g i h (.inr u) (logV i l) := by
  induction p with
  | endp ok => exact .done ((j.out _ _ _).mpr ⟨rfl,rfl⟩) ok
  | step a ok n _ ih =>
    exact .more ((j.body _ _ _ _).mpr (.inside a)) ok ((not_congr log_mem).mpr n) ih

theorem unprefix (p : Local g i h (atPrefix (j.start i) r) ls) (a : Run g.H h r k) :
    ∃ l, Local g i k (.inr (.base (j.start i))) l := by
  induction a generalizing ls with
  | nil => exact ⟨_,p⟩
  | add _ _ ih =>
    simp only [atPrefix] at p
    cases p with
    | done e _ => have := (j.out _ _ _).mp e; simp at this
    | more e _ _ t =>
      have m := (j.body _ _ _ _).mp e
      cases m
      exact ih t

theorem addPrefix {l} (p : Local g i k (.inr (.base (j.start i))) (logV i l))
    (a : Run g.H h r k) :
    ∃ vs, Local g i h (atPrefix (j.start i) r) vs ∧
      ∀ z, q i (.inl z) ∈ vs → z.length ≤ r.length := by
  induction a with
  | nil => exact ⟨_,p,by simp [logV]⟩
  | @add h c r k ok _ ih =>
    obtain ⟨vs,u,b⟩ := ih p
    have n : q i (.inl (c::r)) ∉ vs := by
      intro m; have := b _ m; simp at this; omega
    refine ⟨_,.more ((j.body _ _ _ _).mpr .pre) ok n u,?_⟩
    intro z m
    rcases List.mem_cons.mp m with e|d
    · cases e; exact Nat.le_refl _
    have := b z d
    simp; omega

theorem read_iff (i : I) : Query g i ↔ linked j i := by
  have a := j.valid
  cases a with
  | add ok run =>
    unfold linked
    rw [← coloured_linkage w]
    constructor
    · rintro ⟨_,_,_,e,_,p⟩
      obtain ⟨act,rfl,rfl⟩ := (j.entry _ _ _).mp e
      obtain ⟨_,q⟩ := unprefix j p run
      obtain ⟨_,r,_⟩ := read j q
      exact ⟨act,_,r⟩
    · rintro ⟨act,_,p⟩
      obtain ⟨_,r,_⟩ := addPrefix j (writeLocal j p) run
      exact ⟨_,_,_,(j.entry _ _ _).mpr ⟨act,rfl,rfl⟩,ok,r⟩

theorem full_interface : Logic.Interface (Reach g) s p g.J (linked j) := by
  have a : Query g = linked j := funext fun i => propext (read_iff j i)
  rw [← a]
  exact interface g

theorem kernels : (∃ K, Logic.Kernel (Reach g) K) ↔ ∃ k, Logic.Solves g.J (linked j) k :=
  Logic.lift_iff (full_interface j)
#print axioms kernels
end Unified
