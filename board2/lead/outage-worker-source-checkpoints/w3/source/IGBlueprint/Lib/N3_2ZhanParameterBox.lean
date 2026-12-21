import IGBlueprint.Lib.N3_2ZhanLogPrimitive
import InteractingSLE.Spec.ZhanGT4.ItoField

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N3_2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact positive protected boxes supply the actual regularity and
one deterministic finite derivative bound for a smooth function of the
jointly continuous geometric parameters. -/
theorem smooth_parameter_log_box {f : E→ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f S)
    {b c y ρ : ℝ} (hρ : 0<ρ)
    {v v₁ v₂ v₃ vt : ℝ→ℝ→E}
    (hMem : ∀ t∈Icc b c,∀ x∈Icc (y-3*ρ) (y+3*ρ),v t x∈S)
    (hvc : ContinuousOn (fun p : ℝ×ℝ=>v p.1 p.2) (Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)))
    (hvc₁ : ContinuousOn (fun p : ℝ×ℝ=>v₁ p.1 p.2) (Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)))
    (hvc₂ : ContinuousOn (fun p : ℝ×ℝ=>v₂ p.1 p.2) (Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)))
    (hvc₃ : ContinuousOn (fun p : ℝ×ℝ=>v₃ p.1 p.2) (Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)))
    (hvct : ContinuousOn (fun p : ℝ×ℝ=>vt p.1 p.2) (Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)))
    (h₁ : ∀ t∈Icc b c,∀ x,|x-y|<3*ρ→HasDerivAt (v t) (v₁ t x) x)
    (h₂ : ∀ t∈Icc b c,∀ x,|x-y|<3*ρ→HasDerivAt (v₁ t) (v₂ t x) x)
    (h₃ : ∀ t∈Icc b c,∀ x,|x-y|<3*ρ→HasDerivAt (v₂ t) (v₃ t x) x)
    (ht : ∀ t∈Icc b c,∀ x,|x-y|<3*ρ→HasDerivWithinAt (fun s=>v s x) (vt t x) (Icc b c) t) :
    let L := fun t x=>f (v t x)
    let Lx := fun t x=>jetLift f (v t x,v₁ t x)
    let Lxx := fun t x=>jetLift (jetLift f) ((v t x,v₁ t x),(v₁ t x,v₂ t x))
    let Lxxx := fun t x=>jetLift (jetLift (jetLift f))
      (((v t x,v₁ t x),(v₁ t x,v₂ t x)),((v₁ t x,v₂ t x),(v₂ t x,v₃ t x)))
    let Lt := fun t x=>jetLift f (v t x,vt t x)
    ∃ K : ℝ,IsLogField L Lx Lxx Lxxx Lt b c y ρ K := by
  intro L Lx Lxx Lxxx Lt
  let C := Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)
  let U := Icc b c×ˢ{z : ℝ||z-y|<3*ρ}
  have hUC : U⊆C := by
    intro p hp
    obtain ⟨hlo,hhi⟩ := abs_lt.1 hp.2
    exact ⟨hp.1,by constructor <;> linarith⟩
  have hComp : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hmap : MapsTo (fun p : ℝ×ℝ=>v p.1 p.2) C S := fun p hp=>hMem p.1 hp.1 p.2 hp.2
  have hJ₁ := jetLift_smooth hS hf
  have hJ₂ := jetLift_smooth (hS.prod isOpen_univ) hJ₁
  have hJ₃ := jetLift_smooth ((hS.prod isOpen_univ).prod isOpen_univ) hJ₂
  have hLc : ContinuousOn (fun p : ℝ×ℝ=>L p.1 p.2) C := hf.continuousOn.comp hvc hmap
  have hLxc : ContinuousOn (fun p : ℝ×ℝ=>Lx p.1 p.2) C := hJ₁.continuousOn.comp
    (hvc.prodMk hvc₁) (fun p hp=>⟨hmap hp,mem_univ _⟩)
  have hLxxc : ContinuousOn (fun p : ℝ×ℝ=>Lxx p.1 p.2) C := hJ₂.continuousOn.comp
    ((hvc.prodMk hvc₁).prodMk (hvc₁.prodMk hvc₂)) (fun p hp=>⟨⟨hmap hp,mem_univ _⟩,mem_univ _⟩)
  have hLxxxc : ContinuousOn (fun p : ℝ×ℝ=>Lxxx p.1 p.2) C := hJ₃.continuousOn.comp
    (((hvc.prodMk hvc₁).prodMk (hvc₁.prodMk hvc₂)).prodMk
      ((hvc₁.prodMk hvc₂).prodMk (hvc₂.prodMk hvc₃)))
    (fun p hp=>⟨⟨⟨hmap hp,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩)
  have hLtc : ContinuousOn (fun p : ℝ×ℝ=>Lt p.1 p.2) C := hJ₁.continuousOn.comp
    (hvc.prodMk hvct) (fun p hp=>⟨hmap hp,mem_univ _⟩)
  obtain ⟨M₀,hM₀⟩ := hComp.exists_bound_of_continuousOn hLc
  obtain ⟨M₁,hM₁⟩ := hComp.exists_bound_of_continuousOn hLxc
  obtain ⟨M₂,hM₂⟩ := hComp.exists_bound_of_continuousOn hLxxc
  obtain ⟨M₃,hM₃⟩ := hComp.exists_bound_of_continuousOn hLxxxc
  obtain ⟨M₄,hM₄⟩ := hComp.exists_bound_of_continuousOn hLtc
  let K := max |M₀| (max |M₁| (max |M₂| (max |M₃| |M₄|)))
  have hK : 0≤K := (abs_nonneg M₀).trans (le_max_left _ _)
  have hJet (t : ℝ) (ht' : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) :=
    smooth_parameter_log_jets hS hf (hmap (hUC ⟨ht',hx⟩))
      (h₁ t ht' x hx) (h₂ t ht' x hx) (h₃ t ht' x hx) (ht t ht' x hx)
  refine ⟨K,⟨hρ,hK,fun t ht' x hx=>(hJet t ht' x hx).1,
    fun t ht' x hx=>(hJet t ht' x hx).2.1,fun t ht' x hx=>(hJet t ht' x hx).2.2.1,
    fun t ht' x hx=>(hJet t ht' x hx).2.2.2,hLc.mono hUC,hLxc.mono hUC,hLxxc.mono hUC,hLtc.mono hUC,?_⟩⟩
  intro t ht' x hx
  have hp := hUC (show (t,x)∈U from ⟨ht',hx⟩)
  have hM0 := (hM₀ _ hp).trans (le_abs_self M₀)
  have hM1 := (hM₁ _ hp).trans (le_abs_self M₁)
  have hM2 := (hM₂ _ hp).trans (le_abs_self M₂)
  have hM3 := (hM₃ _ hp).trans (le_abs_self M₃)
  have hM4 := (hM₄ _ hp).trans (le_abs_self M₄)
  simp only [Real.norm_eq_abs] at hM0 hM1 hM2 hM3 hM4
  exact ⟨hM0.trans (le_max_left _ _),hM1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hM2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hM3.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    hM4.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))⟩

end IGBlueprint.Lib.N3_2
