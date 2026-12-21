import IGBlueprint.Lib.N3_2ZhanDensityLogEq
import IGBlueprint.Lib.N3_2ZhanFixedParameter
import InteractingSLE.Spec.ZhanGT4.DualD6

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The genuine scalar density factors read by either frozen
coordinate at one corner of a protected rectangle. -/
structure IntermediateCorner where
  A : ℝ
  O : ℝ
  B : ℝ
  C : ℝ
  A1 : ℝ
  O1 : ℝ
  B1 : ℝ
  C1 : ℝ
  logF : ℝ

def IntermediateCorner.det (d : IntermediateCorner) : ℝ := d.B1*d.C1/(d.B-d.C)^2
def IntermediateCorner.cross (d : IntermediateCorner) : ℝ := intermediateCross d.A d.B d.C d.O
def IntermediateCorner.noise (d : IntermediateCorner) : ℝ := d.A1*d.O1/(d.A-d.O)^2

/-- Exchange the two actual views, taking the coordinate translation
along with all four physical real image points. -/
def IntermediateCorner.swap (d : IntermediateCorner) (z : ℝ) : IntermediateCorner :=
  ⟨d.O-z,d.A-z,d.C-z,d.B-z,d.O1,d.A1,d.C1,d.B1,d.logF⟩

theorem intermediate_corner_swap (d : IntermediateCorner) (z : ℝ) :
    (d.swap z).det=d.det ∧ (d.swap z).cross=d.cross ∧
      (d.swap z).noise=d.noise ∧ (d.swap z).logF=d.logF := by
  have he : (d.swap z).B-(d.swap z).C= -(d.B-d.C) := by simp [IntermediateCorner.swap];ring
  have hE : (d.swap z).A-(d.swap z).O= -(d.A-d.O) := by simp [IntermediateCorner.swap];ring
  have h₁ : (d.swap z).A-(d.swap z).B=d.O-d.C := by simp [IntermediateCorner.swap];ring
  have h₂ : (d.swap z).O-(d.swap z).C=d.A-d.B := by simp [IntermediateCorner.swap];ring
  have h₃ : (d.swap z).A-(d.swap z).C=d.O-d.B := by simp [IntermediateCorner.swap];ring
  have h₄ : (d.swap z).O-(d.swap z).B=d.A-d.C := by simp [IntermediateCorner.swap];ring
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [IntermediateCorner.det,he,neg_sq,IntermediateCorner.swap]
    rw [mul_comm d.C1]
  · simp only [IntermediateCorner.cross,intermediateCross,h₁,h₂,h₃,h₄]
    rw [mul_comm (d.O-d.C),mul_comm (d.O-d.B)]
  · simp only [IntermediateCorner.noise,hE,neg_sq,IntermediateCorner.swap]
    rw [mul_comm d.O1]

/-- Read the two marked drivers, two force marks and their four
local chart derivatives from an actual frozen coordinate. -/
def intermediateCornerAt (W W' a V : ℝ→ℝ) (φ : ℂ→ℂ) (ζ ζ₀ t : ℝ) : IntermediateCorner :=
  ⟨frzA W W' a φ 0 t,frzImg W' a ζ₀ t,(ownExt W W' a φ t (V t)).re,frzImg W' a ζ t,
   frzA W W' a φ 1 t,frzImgD W' a ζ₀ t,(deriv (ownExt W W' a φ t) (V t)).re,frzImgD W' a ζ t,
   frzLogF W W' a φ t⟩

def cornerDensity (k ρ s r₁ r₂ : ℝ) (d : IntermediateCorner) : ℝ :=
  intermediateDensity k ρ s r₁ r₂ d.det d.cross d.noise (Real.exp d.logF)

/-- The actual common density is invariant under rebasing and
exchanging the two frozen-coordinate records. -/
theorem cornerDensity_swap (k ρ s r₁ r₂ : ℝ) (d : IntermediateCorner) (z : ℝ) :
    cornerDensity k ρ s r₂ r₁ (d.swap z)=cornerDensity k ρ s r₁ r₂ d := by
  obtain ⟨hD,hR,hN,hF⟩ := intermediate_corner_swap d z
  unfold cornerDensity
  rw [hD,hR,hN,hF]
  unfold intermediateDensity
  ring

/-- At strictly positive own time, the actual one-coordinate log
density exponentiates to the corresponding full common density. -/
theorem cornerDensity_eq_exp {k ρ s r₂ P Q Z J x : ℝ} {d : IntermediateCorner}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hXP : x≠P) (hXQ : x≠Q) (hZ : Z≠0) (hJ : 0<J) (hD : 0<d.det)
    (hA1 : 0<d.A1) (hO1 : 0<d.O1) (hAO : d.A≠d.O)
    (hR : d.cross∈Ioo (0:ℝ) 1) :
    cornerDensity k ρ s (intermediateOneFactor k ρ |x-P| |x-Q| |Z| J) r₂ d=
      s^((ρ+2)*(k-6-ρ)/(2*k))*r₂*
        Real.exp (intermediateLogField k ρ P Q Z J d.det d.O d.O1 d.C d.B
          d.logF d.A d.A1 x) :=
  (exp_intermediateLogField hk hk4 hρ hXP hXQ hZ hJ hD hA1 hO1 hAO hR).symm

end IGBlueprint.Lib.N3_2
