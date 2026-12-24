import Logic
/- The core graph after suppressing private, internally legal wire chains.
   Each step carries FIRST and LAST colour. Q edges (including the entry)
   are literal arcs. A log includes both endpoints. -/
namespace Ports
inductive Mode where | L | S | R deriving DecidableEq
open Mode
inductive V (I X : Type) where
 | p (i : I) | y (i : I) | c (i : I) | d (i : I) | s | q (i : I) (x : X)
open V
variable {I X C : Type}
structure Spec (I X C : Type) where
 H : C → C → Prop
 J : I → I → Prop
 irr : ∀ i, ¬ J i i
 mode : Mode
 a : C
 b : C
 beta : C
 first : C
 last : C
 block : ¬ H a b
 ret : H beta b
 l : mode = L → a = b
 st : mode ≠ L → H a first
 ss : mode = S → ¬ H b a
 rr : mode = R → H last b ∧ H b a ∧ H a a ∧ H b b
 enter : I → X → C → Prop
 inner : I → X → X → C → Prop
 finish : I → X → C → Prop

variable (g : Spec I X C)
-- c,d are harmless extra vertices in L and S, with only an exit to s.
inductive E : V I X → V I X → C → C → Prop where
 | py : E (p i) (y i) g.a g.a
 | ys : E (y i) s g.b g.b
 | Lwire : g.mode = L → g.J i j → E (p i) (p j) g.a g.a
 | Swire : g.mode = S → g.J i j → E (y i) (p j) g.first g.b
 | yc : g.mode = R → E (y i) (c i) g.first g.last
 | cp : g.mode = R → E (c i) (p i) g.a g.a
 | cd : g.mode = R → E (c i) (d i) g.b g.b
 | dy : g.mode = R → E (d i) (y i) g.b g.b
 | Rwire : g.mode = R → g.J i j → E (d i) (c j) g.a g.a
 | cs : g.mode ≠ R → E (c i) s g.b g.b
 | ds : g.mode ≠ R → E (d i) s g.b g.b
 | yq : g.mode ≠ R → g.enter i x f → E (y i) (q i x) f f
 | dq : g.mode = R → g.enter i x f → E (d i) (q i x) f f
 | qq : g.inner i x z f → E (q i x) (q i z) f f
 | qs : g.finish i x f → E (q i x) s f f
 | qy : E (q i x) (y i) g.beta g.beta

def ok (h : Option C) (f : C) := ∀ e, h = some e → g.H e f
inductive Path : Option C → V I X → List (V I X) → V I X → Prop where
 | stop : Path h v [v] v
 | go : E g u v f l → ok g h f → u ∉ vs → Path (some l) v vs t → Path h u (u::vs) t

def Reach (u v : V I X) := u ≠ v ∧ ∃ vs, Path g none u vs v

-- Local, unguarded simple query to the exit.
inductive Local (i : I) : C → X → List (V I X) → Prop where
 | done : g.finish i x f → g.H h f → Local i h x [q i x,s]
 | more : g.inner i x z f → g.H h f → q i x ∉ vs → Local i f z vs →
     Local i h x (q i x::vs)
def Query (i : I) := ∃ x f vs, g.enter i x f ∧
    g.H (if g.mode = R then g.b else g.a) f ∧ Local g i f x vs

variable {g} {i j : I} {x : X} {h : C} {vs : List (V I X)} {u t : V I X}
theorem head {k} (r : Path g k u vs t) : u ∈ vs := by cases r <;> simp
theorem sink {k} (r : Path g k s vs t) : t = s := by
  cases r with
  | stop => rfl
  | go e _ _ _ => cases e

def GoalV (v : V I X) := v = s ∨ ∃ j, v = p j
theorem private_only (r : Path g (some h) (q i x) vs t) (a : y i ∉ vs) (b : GoalV t) :
    t = s ∧ ∃ ws, Local g i h x ws ∧ ∀ v, v ∈ ws → v ∈ vs := by
  induction vs generalizing x h with
  | nil => cases r
  | cons w vs ih =>
    cases r with
    | stop => simp [GoalV] at b
    | go e k n r =>
      simp only [List.mem_cons,not_or] at a
      cases e with
      | qy => exact (a.2 (head r)).elim
      | qs =>
        have st := sink r
        exact ⟨st,_,.done ‹_› (k _ rfl),by
          have m := head r
          simp only [List.mem_cons,List.not_mem_nil]
          grind⟩
      | qq =>
        obtain ⟨st,ws,l,sub⟩ := ih r a.2
        exact ⟨st,_,.more ‹_› (k _ rfl) (fun z => n (sub _ z)) l,by
          simp only [List.mem_cons]
          grind⟩

theorem local_path (r : Local g i h x vs) :
    Path g (some h) (q i x) vs s ∧ ∀ v, v ∈ vs → v = s ∨ ∃ z, v = q i z := by
  induction r with
  | done e k =>
    exact ⟨.go (.qs e) (by simpa [ok]) (by simp) .stop, by simp⟩
  | more e k n _ ih =>
    exact ⟨.go (.qq e) (by simpa [ok]) n ih.1,by
      simp only [List.mem_cons]
      grind⟩

theorem stop_port {f} (r : Path g (some f) (p i) vs t) (ban : ¬g.H f g.a) :
    t = p i := by
  cases r with
  | stop => rfl
  | go e k _ _ => cases e <;> exact (ban (k _ rfl)).elim

-- A foreign c already visited cannot be used to complete the next M chain.
theorem foreign_port (r : Path g (some g.a) (p j) vs t) (m : g.mode = R)
    (ban : c j ∉ vs) (b : GoalV t) : t = p j := by
  cases r with
  | stop => rfl
  | go e _ _ r =>
    cases e with
    | Lwire l _ => simp [m] at l
    | py =>
      cases r with
      | stop => simp [GoalV] at b
      | go e k _ r =>
        cases e with
        | ys => exact (g.block (k _ rfl)).elim
        | yq n _ => exact (n m).elim
        | Swire l _ => simp [m] at l
        | yc _ => simp at ban; exact (ban (head r)).elim

theorem foreign_c (r : Path g (some g.a) (c j) vs t) (m : g.mode = R)
    (b : GoalV t) : t = p j := by
  cases r with
  | stop => simp [GoalV] at b
  | go e k n r =>
    cases e with
    | cp _ => exact foreign_port r m n b
    | cd _ => exact (g.block (k _ rfl)).elim
    | cs no => exact (no m).elim

def Answer (g : Spec I X C) (i : I) (t : V I X) :=
  (t = s ∧ Query g i) ∨ ∃ j, t = p j ∧ g.J i j
theorem sound (r : Reach g (p i) t) (b : GoalV t) : Answer g i t := by
  obtain ⟨ne,vs,r⟩ := r
  cases r with
  | stop => exact (ne rfl).elim
  | go e _ np r =>
    cases e with
    | Lwire m j =>
      have ban : ¬g.H g.a g.a := fun a => g.block (g.l m ▸ a)
      exact .inr ⟨_,stop_port r ban,j⟩
    | py =>
      cases r with
      | stop => simp [GoalV] at b
      | go e k ny r =>
        cases e with
        | ys => exact (g.block (k _ rfl)).elim
        | Swire m j => exact .inr ⟨_,stop_port r (g.ss m),j⟩
        | yq m a =>
          obtain ⟨st,ws,l,_⟩ := private_only r ny b
          exact .inl ⟨st,_,_,ws,a,by rw [if_neg m]; exact k _ rfl,l⟩
        | yc m =>
          cases r with
          | stop => simp [GoalV] at b
          | go e _ _ r =>
            cases e with
            | cs no => exact (no m).elim
            | cp _ => simp at np; exact (np (head r)).elim
            | cd _ =>
              cases r with
              | stop => simp [GoalV] at b
              | go e k _ r =>
                cases e with
                | ds no => exact (no m).elim
                | dy _ => simp at ny; exact (ny (head r)).elim
                | Rwire _ j => exact .inr ⟨_,foreign_c r m b,j⟩
                | dq _ a =>
                  simp at ny
                  obtain ⟨st,ws,l,_⟩ := private_only r ny b
                  exact .inl ⟨st,_,_,ws,a,by rw [if_pos m]; exact k _ rfl,l⟩

theorem wire (e : g.J i j) : Reach g (p i) (p j) := by
  have n : i ≠ j := by rintro rfl; exact g.irr _ e
  refine ⟨by simp [n],?_⟩
  cases m : g.mode with
  | L => exact ⟨_,.go (.Lwire m e) (by simp [ok]) (by simp [n]) .stop⟩
  | S =>
    have h := g.st (by simp [m])
    refine ⟨_,.go .py (by simp [ok]) ?_ (.go (.Swire m e) (by simpa [ok]) (by simp) .stop)⟩
    simp [n]
  | R =>
    obtain ⟨k,l,u,_⟩ := g.rr m
    have h := g.st (by simp [m])
    refine ⟨_,.go .py ?_ ?_ (.go (.yc m) ?_ ?_ (.go (.cd m) ?_ ?_
      (.go (.Rwire m e) ?_ ?_ (.go (.cp m) ?_ ?_ .stop))))⟩ <;> simp_all [ok]

theorem read_query (e : Query g i) : Reach g (p i) s := by
  obtain ⟨x,f,ws,a,k,l⟩ := e
  obtain ⟨r,sub⟩ := local_path l
  have np : p i ∉ ws := by intro h; simpa using sub _ h
  have ny : y i ∉ ws := by intro h; simpa using sub _ h
  refine ⟨by simp,?_⟩
  by_cases m : g.mode = R
  · have nc : c i ∉ ws := by intro h; simpa using sub _ h
    have nd : d i ∉ ws := by intro h; simpa using sub _ h
    obtain ⟨v,_,_,_⟩ := g.rr m
    have h := g.st (by simp [m])
    rw [if_pos m] at k
    refine ⟨_,.go .py ?_ ?_ (.go (.yc m) ?_ ?_ (.go (.cd m) ?_ ?_
      (.go (.dq m a) ?_ nd r)))⟩ <;> simp_all [ok]
  · rw [if_neg m] at k
    refine ⟨_,.go .py ?_ ?_ (.go (.yq m a) ?_ ny r)⟩ <;> simp_all [ok]

theorem interface (g : Spec I X C) : Logic.Interface (Reach g) s p g.J (Query g) where
  sink v := by rintro ⟨n,_,r⟩; exact n (sink r).symm
  distinct i := by simp
  guard v n np := by
    refine ⟨n,?_⟩
    cases v with
    | s => exact (n rfl).elim
    | p i => exact (np _ rfl).elim
    | y i => exact ⟨_,.go .ys (by simp [ok]) (by simp) .stop⟩
    | q i x =>
      refine ⟨_,.go .qy ?_ ?_ (.go .ys ?_ ?_ .stop)⟩ <;> simp [ok,g.ret]
    | c i =>
      by_cases m : g.mode = R
      · have b := (g.rr m).2.2.2
        refine ⟨_,.go (.cd m) ?_ ?_ (.go (.dy m) ?_ ?_ (.go .ys ?_ ?_ .stop))⟩ <;> simp [ok,b]
      exact ⟨_,.go (.cs m) (by simp [ok]) (by simp) .stop⟩
    | d i =>
      by_cases m : g.mode = R
      · have b := (g.rr m).2.2.2
        refine ⟨_,.go (.dy m) ?_ ?_ (.go .ys ?_ ?_ .stop)⟩ <;> simp [ok,b]
      exact ⟨_,.go (.ds m) (by simp [ok]) (by simp) .stop⟩
  wires i j := by
    refine ⟨fun r => ?_,wire⟩
    simpa [Answer] using sound r (.inr ⟨j,rfl⟩)
  inputs i := by
    refine ⟨fun r => ?_,read_query⟩
    simpa [Answer] using sound r (.inl rfl)

theorem existence (g : Spec I X C) :
    (∃ K, Logic.Kernel (Reach g) K) ↔ ∃ k, Logic.Solves g.J (Query g) k :=
  Logic.lift_iff (interface g)
#print axioms interface
#print axioms existence
end Ports
