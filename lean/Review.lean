import Logic
import Paths
namespace Review
open Paths Logic
variable {V C : Type} {H : C → C → Prop} {E : Host V C} {x z : V}

-- The pool needs to cover only colours outside positive cycles.
theorem exception_budget (good : Safe H) (ne : x ≠ z) (l : List C) (all : ∀ c, ¬ TC H c c → c ∈ l) :
    (∃ xs, Walk E H (fun _ => True) none x xs z) ↔
    ∃ m : List V, m.length ≤ 2*l.length+2 ∧ x ∈ m ∧ z ∈ m ∧
       ∃ xs, Walk E H (· ∈ m) none x xs z := by
  constructor
  · rintro ⟨xs,t⟩
    obtain ⟨m,n,w⟩ := mark t l (fun c _ n => all c n)
    exact ⟨x::z::m,by simp; omega,by simp,by simp,xs,
      widen (fun v h => by simp [h]) w (unique t)⟩
  · rintro ⟨m,_,_,_,xs,t⟩
    obtain ⟨ys,w,_,d⟩ := protected_to_simple good t ne
    exact ⟨ys,widen (fun _ _ => trivial) w d⟩

-- The wire-free fragment: one forced sink and a bit per query.
variable {I : Type} {R : V → V → Prop} {s : V} {p : I → V} {Q : I → Prop}
def expected (s : V) (p : I → V) (Q : I → Prop) (v : V) :=
  v = s ∨ ∃ i, v = p i ∧ ¬ Q i

theorem wire_free (h : Interface R s p (fun _ _ => False) Q) (K : V → Prop) :
    Kernel R K ↔ K = expected s p Q := by
  have necessary (K : V → Prop) (k : Kernel R K) : K = expected s p Q := by
    have ks : K s :=
      ((kernel_nor _ _).mp k s).mpr (fun ⟨y,e,_⟩ => h.sink _ e)
    have only (v) (a : K v) (b : v ≠ s) : ∃ i, v = p i := by
      apply Classical.byContradiction
      intro no
      exact k.1 _ _ a ks (h.guard v b (fun i e => no ⟨i,e⟩))
    funext v
    apply propext
    constructor
    · intro a
      by_cases e : v = s
      · exact .inl e
      obtain ⟨i,rfl⟩ := only v a e
      exact .inr ⟨i,rfl,fun m => k.1 _ _ a ks ((h.inputs i).mpr m)⟩
    · rintro (rfl|⟨i,rfl,n⟩)
      · exact ks
      apply Classical.byContradiction
      intro no
      obtain ⟨y,r,m⟩ := k.2 _ no
      by_cases e : y = s
      · subst y; exact n ((h.inputs i).mp r)
      obtain ⟨j,rfl⟩ := only y m e
      exact (h.wires i j).mp r
  refine ⟨necessary K,?_⟩
  intro eq
  obtain ⟨L,k⟩ := (lift_iff h).mpr ⟨fun i => ¬ Q i, by simp [Solves]⟩
  rw [eq,← necessary L k]
  exact k

theorem supplied_pair {p : Bool → V} {q : Bool → Prop}
    (h : Interface R s p (fun _ _ => False) q) (sep : p false ≠ p true) :
    Kernel R (fun v => v = s ∨ v = p true) ↔ q false ∧ ¬ q true := by
  rw [wire_free h]
  constructor
  · intro eq
    have a := congrFun eq (p false)
    have b := congrFun eq (p true)
    simp [expected, Bool.exists_bool, h.distinct, sep, Ne.symm sep] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    funext v
    simp [expected, Bool.exists_bool, a,b]
end Review
