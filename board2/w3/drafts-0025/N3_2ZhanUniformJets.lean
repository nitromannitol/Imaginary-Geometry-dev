import IGBlueprint.Lib.N3_2ZhanRawParameter

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact protected parameter range and compact first through third
parameter-jet ranges provide a single deterministic bound for every
path and time box in the same protection. -/
theorem uniform_parameter_jet_bound {f : E→ℝ} {U A J : Set E}
    (hU : IsOpen U) (hA : IsCompact A) (hJ : IsCompact J) (hAU : A⊆U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) :
    ∃ K : ℝ,0≤K ∧ ∀ v∈A,∀ v₁∈J,∀ v₂∈J,∀ v₃∈J,∀ vt∈J,
      |f v|≤K ∧ |jetLift f (v,v₁)|≤K ∧
      |jetLift (jetLift f) ((v,v₁),(v₁,v₂))|≤K ∧
      |jetLift (jetLift (jetLift f))
        (((v,v₁),(v₁,v₂)),((v₁,v₂),(v₂,v₃)))|≤K ∧
      |jetLift f (v,vt)|≤K := by
  let A₁ := A×ˢJ
  let J₁ := J×ˢJ
  let A₂ := A₁×ˢJ₁
  let J₂ := J₁×ˢJ₁
  let A₃ := A₂×ˢJ₂
  have hc₁ : IsCompact A₁ := hA.prod hJ
  have hcJ₁ : IsCompact J₁ := hJ.prod hJ
  have hc₂ : IsCompact A₂ := hc₁.prod hcJ₁
  have hc₃ : IsCompact A₃ := hc₂.prod (hcJ₁.prod hcJ₁)
  have h₁ := jetLift_smooth hU hf
  have h₂ := jetLift_smooth (hU.prod isOpen_univ) h₁
  have h₃ := jetLift_smooth ((hU.prod isOpen_univ).prod isOpen_univ) h₂
  obtain ⟨M₀,hM₀⟩ := hA.exists_bound_of_continuousOn (hf.continuousOn.mono hAU)
  obtain ⟨M₁,hM₁⟩ := hc₁.exists_bound_of_continuousOn
    (h₁.continuousOn.mono (fun _ h=>⟨hAU h.1,mem_univ _⟩))
  obtain ⟨M₂,hM₂⟩ := hc₂.exists_bound_of_continuousOn
    (h₂.continuousOn.mono (fun _ h=>⟨⟨hAU h.1.1,mem_univ _⟩,mem_univ _⟩))
  obtain ⟨M₃,hM₃⟩ := hc₃.exists_bound_of_continuousOn
    (h₃.continuousOn.mono (fun _ h=>⟨⟨⟨hAU h.1.1.1,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩))
  let K := |M₀|+|M₁|+|M₂|+|M₃|
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro v hv v₁ hv₁ v₂ hv₂ v₃ hv₃ vt hvt
  have hb₀ := (hM₀ v hv).trans (le_abs_self M₀)
  have hb₁ := (hM₁ (v,v₁) ⟨hv,hv₁⟩).trans (le_abs_self M₁)
  have hb₂ := (hM₂ ((v,v₁),(v₁,v₂)) ⟨⟨hv,hv₁⟩,hv₁,hv₂⟩).trans (le_abs_self M₂)
  have hb₃ := (hM₃ (((v,v₁),(v₁,v₂)),((v₁,v₂),(v₂,v₃)))
    ⟨⟨⟨hv,hv₁⟩,hv₁,hv₂⟩,⟨hv₁,hv₂⟩,hv₂,hv₃⟩).trans (le_abs_self M₃)
  have hbt := (hM₁ (v,vt) ⟨hv,hvt⟩).trans (le_abs_self M₁)
  simp only [Real.norm_eq_abs] at hb₀ hb₁ hb₂ hb₃ hbt
  have h0 := abs_nonneg M₀
  have h1 := abs_nonneg M₁
  have h2 := abs_nonneg M₂
  have h3 := abs_nonneg M₃
  dsimp only [K]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end IGBlueprint.Lib.N3_2
