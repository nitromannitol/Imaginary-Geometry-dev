import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of the ordinary differential of a smooth scalar function
on a parameter and its velocity. Iterating this operation yields real
spatial jets of the actual multiple-factor log-density without
additional symbolic differentiations. -/
def jetLift (f : E→ℝ) (p : E×E) : ℝ := fderiv ℝ f p.1 p.2

theorem jetLift_smooth {f : E→ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f S) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (jetLift f) (S×ˢuniv) := by
  have hFd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) S :=
    hf.fderiv_of_isOpen hS (by simp)
  exact (hFd.comp contDiff_fst.contDiffOn (fun p hp=>hp.1)).clm_apply contDiff_snd.contDiffOn

theorem jetLift_derivAt {f : E→ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f S)
    {v : ℝ→E} {x : ℝ} {w : E} (hx : v x∈S) (hv : HasDerivAt v w x) :
    HasDerivAt (fun u=>f (v u)) (jetLift f (v x,w)) x :=
  ((hf.differentiableOn (by simp) _ hx).differentiableAt (hS.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt x hv

theorem jetLift_derivWithinAt {f : E→ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f S)
    {v : ℝ→E} {I : Set ℝ} {x : ℝ} {w : E} (hx : v x∈S) (hv : HasDerivWithinAt v w I x) :
    HasDerivWithinAt (fun u=>f (v u)) (jetLift f (v x,w)) I x :=
  ((hf.differentiableOn (by simp) _ hx).differentiableAt (hS.mem_nhds hx)).hasFDerivAt.comp_hasDerivWithinAt x hv

/-- Third order space differentiability and the one-sided time derivative
of one smooth finite-dimensional density expression in its actual
space-dependent parameter paths. -/
theorem smooth_parameter_log_jets {f : E→ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f S)
    {v v₁ v₂ v₃ vt : ℝ→ℝ→E} {t x : ℝ} {I : Set ℝ}
    (hv : v t x∈S)
    (hv₁ : HasDerivAt (v t) (v₁ t x) x)
    (hv₂ : HasDerivAt (v₁ t) (v₂ t x) x)
    (hv₃ : HasDerivAt (v₂ t) (v₃ t x) x)
    (hvt : HasDerivWithinAt (fun s=>v s x) (vt t x) I t) :
    let L := fun t x=>f (v t x)
    let Lx := fun t x=>jetLift f (v t x,v₁ t x)
    let Lxx := fun t x=>jetLift (jetLift f) ((v t x,v₁ t x),(v₁ t x,v₂ t x))
    let Lxxx := fun t x=>jetLift (jetLift (jetLift f))
      (((v t x,v₁ t x),(v₁ t x,v₂ t x)),((v₁ t x,v₂ t x),(v₂ t x,v₃ t x)))
    let Lt := fun t x=>jetLift f (v t x,vt t x)
    HasDerivAt (L t) (Lx t x) x ∧ HasDerivAt (Lx t) (Lxx t x) x ∧
      HasDerivAt (Lxx t) (Lxxx t x) x ∧ HasDerivWithinAt (fun s=>L s x) (Lt t x) I t := by
  intro L Lx Lxx Lxxx Lt
  have h₁ := jetLift_smooth hS hf
  have h₂ := jetLift_smooth (hS.prod isOpen_univ) h₁
  exact ⟨jetLift_derivAt hS hf hv hv₁,
    jetLift_derivAt (hS.prod isOpen_univ) h₁ ⟨hv,mem_univ _⟩ (hv₁.prodMk hv₂),
    jetLift_derivAt ((hS.prod isOpen_univ).prod isOpen_univ) h₂
      ⟨⟨hv,mem_univ _⟩,mem_univ _⟩ ((hv₁.prodMk hv₂).prodMk (hv₂.prodMk hv₃)),
    jetLift_derivWithinAt hS hf hv hvt⟩

end IGBlueprint.Lib.N3_2
