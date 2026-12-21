import IGBlueprint.Lib.N4_1PairedMeanHarmonic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- Uniform bounds of two discrepancies on the same dense physical
probes control their continuous difference wherever both chart
images are in the corresponding open boundary strips. -/
theorem dense_physical_pair_bound {D : Set ℂ} (hD : IsOpen D)
    {p₁ p₂ : ℂ → ℂ} (hp₁ : ContinuousOn p₁ D) (hp₂ : ContinuousOn p₂ D)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {δ r₁ r₂ : ℂ → ℝ} (hδ : ContinuousOn δ D)
    (hcompare : ∀ z∈D,δ z=r₁ (p₁ z)-r₂ (p₂ z))
    {e : ℕ → ℂ} (he : DenseRange e) {ε : ℝ}
    (h₁ : ∀ k : ℕ,e k∈D → p₁ (e k)∈U → |r₁ (p₁ (e k))|≤ε)
    (h₂ : ∀ k : ℕ,e k∈D → p₂ (e k)∈V → |r₂ (p₂ (e k))|≤ε) :
    ∀ z∈D, p₁ z∈U → p₂ z∈V → |δ z|≤ε+ε := by
  let O := (D∩p₁ ⁻¹' U)∩(D∩p₂ ⁻¹' V)
  have hO : IsOpen O := (hp₁.isOpen_inter_preimage hD hU).inter (hp₂.isOpen_inter_preimage hD hV)
  have hOD : O⊆D := fun _ hz => hz.1.1
  have hcl : O⊆closure (O∩range e) := he.open_subset_closure_inter hO
  have hEq : EqOn (fun z => max (|δ z|-(ε+ε)) 0) (fun _ => (0:ℝ)) (O∩range e) := by
    rintro _ ⟨hz,⟨k,rfl⟩⟩
    have hbound : |δ (e k)|≤ε+ε := by
      rw [hcompare _ (hOD hz)]
      exact (abs_sub _ _).trans (add_le_add (h₁ k (hOD hz) hz.1.2) (h₂ k (hOD hz) hz.2.2))
    exact max_eq_right (sub_nonpos.2 hbound)
  have hc : ContinuousOn (fun z => max (|δ z|-(ε+ε)) 0) O :=
    continuous_max.comp_continuousOn (((hδ.mono hOD).abs.sub continuousOn_const).prodMk continuousOn_const)
  intro z hz hzu hzv
  have h := hEq.of_subset_closure hc continuousOn_const inter_subset_left hcl ⟨⟨hz,hzu⟩,hz,hzv⟩
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h)

/-- A centered harmonic difference has zero inner-bank limit if
the same dense physical tests certify small discrepancies in
shrinking strips of both actual charts. -/
theorem dense_physical_pair_limit {D : Set ℂ} (hD : IsOpen D)
    {p₁ p₂ v : ℂ → ℂ} (hp₁ : ContinuousOn p₁ D) (hp₂ : ContinuousOn p₂ D)
    {δ r₁ r₂ m : ℂ → ℝ} (hδ : ContinuousOn δ D)
    (hcompare : ∀ z∈D,δ z=r₁ (p₁ z)-r₂ (p₂ z))
    {e : ℕ → ℂ} (he : DenseRange e)
    {x : ℂ} {y y' : ℝ}
    (hv : ∀ᶠ z in 𝓝[H] x,v z∈D)
    (hm : m =ᶠ[𝓝[H] x] δ ∘ v)
    (hp₁lim : Tendsto (p₁ ∘ v) (𝓝[H] x) (𝓝[H] (y:ℂ)))
    (hp₂lim : Tendsto (p₂ ∘ v) (𝓝[H] x) (𝓝[H] (y':ℂ)))
    {a₁ b₁ a₂ b₂ : ℝ} (hy : y∈Icc a₁ b₁) (hy' : y'∈Icc a₂ b₂)
    (h₁ : ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈D →
      p₁ (e k)∈{z | a₁-η<z.re ∧ z.re<b₁+η ∧ 0<z.im ∧ z.im<η} →
      |r₁ (p₁ (e k))|≤ε)
    (h₂ : ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈D →
      p₂ (e k)∈{z | a₂-η<z.re ∧ z.re<b₂+η ∧ 0<z.im ∧ z.im<η} →
      |r₂ (p₂ (e k))|≤ε) :
    Tendsto m (𝓝[H] x) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η₁,hη₁,hb₁⟩ := h₁ (ε/3) (by positivity)
  obtain ⟨η₂,hη₂,hb₂⟩ := h₂ (ε/3) (by positivity)
  let U := {z : ℂ | a₁-η₁<z.re ∧ z.re<b₁+η₁ ∧ 0<z.im ∧ z.im<η₁}
  let V := {z : ℂ | a₂-η₂<z.re ∧ z.re<b₂+η₂ ∧ 0<z.im ∧ z.im<η₂}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hstrip {a b t η : ℝ} (ht : t∈Icc a b) (hη : 0<η) {g : ℂ → ℂ}
      (hg : Tendsto g (𝓝[H] x) (𝓝[H] (t:ℂ))) :
      ∀ᶠ z in 𝓝[H] x, g z∈{z | a-η<z.re ∧ z.re<b+η ∧ 0<z.im ∧ z.im<η} := by
    let O := {z : ℂ | a-η<z.re ∧ z.re<b+η ∧ z.im<η}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const))
    have htO : (t:ℂ)∈O := by
      change a-η<t ∧ t<b+η ∧ (0:ℝ)<η
      exact ⟨(sub_lt_self a hη).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hη),hη⟩
    filter_upwards [(tendsto_nhdsWithin_iff.1 hg).1.eventually (hO.mem_nhds htO),
      (tendsto_nhdsWithin_iff.1 hg).2] with z hz hzH
    exact ⟨hz.1,hz.2.1,hzH,hz.2.2⟩
  filter_upwards [hv,hm,hstrip hy hη₁ hp₁lim,hstrip hy' hη₂ hp₂lim] with z hz heq hzU hzV
  have hbound := dense_physical_pair_bound hD hp₁ hp₂ hU hV hδ hcompare he hb₁ hb₂ _ hz hzU hzV
  change m z=δ (v z) at heq
  rw [Real.dist_eq,sub_zero,heq]
  exact hbound.trans_lt (by linarith)

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.dense_physical_pair_limit
