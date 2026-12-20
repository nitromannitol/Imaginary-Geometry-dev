import IGBlueprint.Lib.N4_1AmbientBankCertificate

/-! Bank probes can be chosen at fixed physical points. The paired
harmonic profile is continuous on the common active domain, so the
two countable probe bounds extend to the full open intersection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N4_1

def ambientPhysicalBankGrid (D : ℕ → ℂ) (J : Set ℂ) (a b : ℝ)
    (G : ℂ → ℂ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ, D k∈J →
    G (D k)∈ambientBankStrip a b (1/((m:ℝ)+1)) → |f (D k)|≤1/((n:ℝ)+1)

theorem ambient_physical_bank_grid_measurable {Y : Type} [MeasurableSpace Y]
    (D : ℕ → ℂ) (J : Set ℂ) {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
    {G : Y → ℂ → ℂ} {f : Y → ℂ → ℝ}
    (hG : ∀ k, Measurable (fun y => G y (D k))) (hf : ∀ k, Measurable (fun y => f y (D k))) :
    MeasurableSet {y | ambientPhysicalBankGrid D J (a y) (b y) (G y) (f y)} := by
  have hm (m k : ℕ) : MeasurableSet
      {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))} := by
    unfold ambientBankStrip
    exact (measurableSet_lt (ha.sub_const _) (measurable_re.comp (hG k))).inter
      ((measurableSet_lt (measurable_re.comp (hG k)) (hb.add_const _)).inter
        ((measurableSet_lt measurable_const (measurable_im.comp (hG k))).inter
          (measurableSet_lt (measurable_im.comp (hG k)) measurable_const)))
  have hc (n m k : ℕ) : MeasurableSet {y | D k∈J →
      G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) → |f y (D k)|≤1/((n:ℝ)+1)} := by
    by_cases h : D k∈J
    · simp only [h,true_implies]
      have he : {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
          |f y (D k)|≤1/((n:ℝ)+1)} =
        {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))}ᶜ ∪
          {y | |f y (D k)|≤1/((n:ℝ)+1)} := by ext y; simp only [mem_setOf_eq,mem_union,mem_compl_iff]; tauto
      rw [he]
      exact (hm m k).compl.union (measurableSet_le (continuous_abs.measurable.comp (hf k)) measurable_const)
    · simp [h]
  have he : {y | ambientPhysicalBankGrid D J (a y) (b y) (G y) (f y)} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {y | D k∈J →
        G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) → |f y (D k)|≤1/((n:ℝ)+1)} := by
    ext y
    simp [ambientPhysicalBankGrid]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter (hc n m)

theorem ambient_physical_bank_grid_of_limits (D : ℕ → ℂ) {J : Set ℂ} {a b : ℝ}
    (hab : a≤b) {G : ℂ → ℂ} {f g : ℂ → ℝ}
    (hread : ∀ z∈J, G z∈H → f z= -g (G z))
    (hlim : ∀ x∈Icc a b, Tendsto g (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ambientPhysicalBankGrid D J a b G f := by
  intro n
  obtain ⟨m,hm⟩ := ambient_bank_uniform_bound_of_limits hab hlim n
  refine ⟨m,fun k hk hG => ?_⟩
  rw [hread _ hk hG.2.2.1,abs_neg]
  exact hm _ hG

theorem ambient_physical_pair_grid_bound {D : ℕ → ℂ} (hD : DenseRange D)
    {U J₁ J₂ : Set ℂ} (hU : IsOpen U) (hJ₁ : U⊆J₁) (hJ₂ : U⊆J₂)
    {a₁ b₁ a₂ b₂ : ℝ} {G₁ G₂ : ℂ → ℂ} {f₁ f₂ δ : ℂ → ℝ}
    (hG₁ : ContinuousOn G₁ U) (hG₂ : ContinuousOn G₂ U)
    (hδ : ContinuousOn δ U) (he : ∀ z∈U, δ z=f₂ z-f₁ z)
    (hc₁ : ambientPhysicalBankGrid D J₁ a₁ b₁ G₁ f₁)
    (hc₂ : ambientPhysicalBankGrid D J₂ a₂ b₂ G₂ f₂) :
    ∀ n : ℕ, ∃ m₁ m₂ : ℕ, ∀ z∈U,
      G₁ z∈ambientBankStrip a₁ b₁ (1/((m₁:ℝ)+1)) →
      G₂ z∈ambientBankStrip a₂ b₂ (1/((m₂:ℝ)+1)) → |δ z|≤2/((n:ℝ)+1) := by
  intro n
  obtain ⟨m₁,hm₁⟩ := hc₁ n
  obtain ⟨m₂,hm₂⟩ := hc₂ n
  let S₁ := ambientBankStrip a₁ b₁ (1/((m₁:ℝ)+1))
  let S₂ := ambientBankStrip a₂ b₂ (1/((m₂:ℝ)+1))
  have hopen (a b ε : ℝ) : IsOpen (ambientBankStrip a b ε) :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)))
  let O := U∩G₁ ⁻¹' S₁∩G₂ ⁻¹' S₂
  have hO : IsOpen O := (hG₂.mono inter_subset_left).isOpen_inter_preimage
    (hG₁.isOpen_inter_preimage hU (hopen _ _ _)) (hopen _ _ _)
  have hD' : O⊆closure (O∩range D) := hD.open_subset_closure_inter hO
  have hsmall : EqOn (fun z => max (|δ z|-2/((n:ℝ)+1)) 0) (fun _ => (0:ℝ)) (O∩range D) := by
    rintro _ ⟨hz,⟨k,rfl⟩⟩
    have h₁ := hm₁ k (hJ₁ hz.1.1) hz.1.2
    have h₂ := hm₂ k (hJ₂ hz.1.1) hz.2
    apply max_eq_right
    rw [he _ hz.1.1]
    exact sub_nonpos.2 ((abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring)))
  have hc : ContinuousOn (fun z => max (|δ z|-2/((n:ℝ)+1)) 0) O :=
    continuous_max.comp_continuousOn (((hδ.mono (inter_subset_left.trans inter_subset_left)).abs.sub continuousOn_const).prodMk continuousOn_const)
  refine ⟨m₁,m₂,fun z hz h₁ h₂ => ?_⟩
  have h := hsmall.of_subset_closure hc continuousOn_const inter_subset_left hD' ⟨⟨hz,h₁⟩,h₂⟩
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h)

end IGBlueprint.Lib.N4_1
