module

public import C185Screen.Information

@[expose] public section
noncomputable section
open MeasureTheory Set C185Collar C185Fine
namespace C185Multi
variable {X Y Z A Ω : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [MeasurableSpace Ω]
def delta (d : X → Y) (x : X) (y : Y) : ℝ := by classical exact if d x=y then 1 else 0
def push (d : X → Y) (u : X → ℝ) := runK u (delta d)
def lift (u : X → ℝ) (K : X → A → ℝ) (p : X × A) := u p.1*K p.1 p.2
omit [Fintype X] in
theorem delta_rows (d : X → Y) : Rows (delta d) := by
  classical
  intro x; constructor
  · intro y; unfold delta; split <;> norm_num
  · simp [delta]
omit [Fintype Y] in
private theorem push_eq [DecidableEq Y] (d : X → Y) (u : X → ℝ) (y : Y) :
    push d u y = ∑ x, if d x=y then u x else 0 := by
  classical
  simp [push,runK,delta,mul_ite]
theorem push_contract (d : X → Y) (u v : X → ℝ) :
    C185Poisson.tv (push d u) (push d v) ≤ C185Poisson.tv u v :=
  contraction (delta_rows _) ((hasSum_fintype _).summable) ((hasSum_fintype _).summable)
omit [Fintype Y] in
theorem push_observe (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X)
    (hf : ∀ x, MeasurableSet (f ⁻¹' {x})) (d : X → Y) :
    push d (law P f) = law P (d ∘ f) := by
  classical
  funext y
  let T := Finset.univ.filter fun x => d x=y
  have eq : (d ∘ f) ⁻¹' {y} = f ⁻¹' (↑T : Set _) := by ext; simp [T]
  rw [push_eq,law,eq,← sum_measureReal_preimage_singleton T (fun x _ => hf x)]
  simp [T,Finset.sum_filter,law]
omit [Fintype Y] in
theorem push_after_lift (d : X → Y) (u : X → ℝ) (K : Y → A → ℝ) :
    push (fun z : X × A => (d z.1,z.2)) (lift u (K ∘ d)) = lift (push d u) K := by
  classical
  funext p; rcases p with ⟨y,a⟩
  rw [push_eq,lift,push_eq,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  by_cases h : d x=y
  · simp [lift,h]
  · simp [h]
def draw (f : X × A → Z) (K : X → A → ℝ) (x : X) (z : Z) :=
  ∑ a, K x a * delta f (x,a) z
omit [Fintype X] in
theorem draw_rows (f : X × A → Z) {K : X → A → ℝ} (h : Rows K) : Rows (draw f K) := by
  intro x
  exact compose_rows (K := fun _ : Unit => K x) (L := fun a => delta f (x,a))
    (fun _ => h x) (fun a => delta_rows f (x,a)) ()
omit [Fintype Z] in
theorem draw_action (f : X × A → Z) (u : X → ℝ) (K : X → A → ℝ) :
    runK u (draw f K) = push f (lift u K) := by
  funext z
  simp [push,runK,tsum_fintype,Fintype.sum_prod_type,draw,Finset.mul_sum,lift,mul_assoc]
end C185Multi
