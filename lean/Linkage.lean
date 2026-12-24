import Std
namespace Linkage
variable {V : Type} {E : V → V → Prop} 

/-- Ordinary directed route with both endpoints logged. -/
inductive Route (E : V → V → Prop) : V → List V → V → Prop where
  | stop : Route E x [x] x
  | step : E x y → Route E y xs z → Route E x (x::xs) z

/-- Compressed traces. false is the first phase, true the second.
The only transition from false to true is the distinguished bridge.
The backwards turn may or may not be compatible. -/
inductive Trace (E : V → V → Prop) (u v : V) (back : Prop) :
    Bool → V → List V → V → Prop where
  | stop : Trace E u v back true x [x] x
  | left : E x y → Trace E u v back false y xs z →
      Trace E u v back false x (x::xs) z
  | right : E x y → Trace E u v back true y xs z →
      Trace E u v back true x (x::xs) z
  | switch : back → E x y → Trace E u v back false y xs z →
      Trace E u v back true x (x::xs) z
  | bridge : Trace E u v back true v xs z →
      Trace E u v back false u (u::xs) z

variable {back : Prop} {x u v z : V} {l : List V}
theorem mustCross (t : Trace E u v back false x l z) : u ∈ l := by
  induction l generalizing x with
  | nil => cases t
  | cons a r ih =>
    cases t with
    | left _ f => exact List.mem_cons_of_mem _ (ih f)
    | bridge => exact List.mem_cons_self

theorem suffix (t : Trace E u v back true x l z) (h : u ∉ l) : Route E x l z := by
  induction l generalizing x with
  | nil => cases t
  | cons a r ih =>
    cases t with
    | stop => exact .stop
    | right e f => exact .step e (ih f (fun q => h (List.mem_cons_of_mem _ q)))
    | switch _ _ f => exact (h (List.mem_cons_of_mem _ (mustCross f))).elim

theorem split (t : Trace E u v back false x l z) (d : l.Nodup) :
    ∃ p q, Route E x p u ∧ Route E v q z ∧ l = p ++ q := by
  induction l generalizing x with
  | nil => cases t
  | cons a r ih =>
    cases t with
    | bridge f => exact ⟨[u],r,.stop,suffix f (List.nodup_cons.mp d).1,rfl⟩
    | left e f =>
      obtain ⟨p,q,i,j,rfl⟩ := ih f (List.nodup_cons.mp d).2
      exact ⟨_,q,.step e i,j,rfl⟩

theorem append {p q : List V} (a : Route E x p u) (b : Route E v q z) :
    Trace E u v back false x (p ++ q) z := by
  have tail : Trace E u v back true v q z := by
    suffices ∀ {y r}, Route E y r z → Trace E u v back true y r z from this b
    clear b
    intro y r s
    induction s with
    | stop => exact .stop
    | step e _ ih => exact .right e ih
  induction a with
  | stop => exact .bridge tail
  | step e _ ih => exact .left e (ih tail)

theorem linkage_iff (back : Prop) :
    (∃ l, Trace E u v back false x l z ∧ l.Nodup) ↔
    ∃ p q, Route E x p u ∧ Route E v q z ∧ (p++q).Nodup := by
  constructor
  · rintro ⟨l,t,d⟩
    obtain ⟨p,q,a,b,rfl⟩ := split t d
    exact ⟨p,q,a,b,d⟩
  · rintro ⟨p,q,a,b,d⟩
    exact ⟨_,append a b,d⟩

end Linkage
