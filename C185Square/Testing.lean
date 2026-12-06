module

public import C185Square.Marks
public import C185Square.Histogram
public import C185Physical.Observable
public import C185Poisson.Testing

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology NNReal
namespace C185Square

def fullMass (N : ℕ) (μ : Measure ℝ) (s : ℝ) (w : Edge N → Fin 3) :=
  (grid N μ).real (squareField N s ⁻¹' {w})

end C185Square
