import IGBlueprint.Geometry
import Mathlib.Topology.MetricSpace.Thickening

/-! A countable measurable certificate records uniform smallness of the
active mean profile near a compact interval of surviving real boundary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
namespace IGBlueprint.Lib.N4_1

def ambientBankStrip (a b ε : ℝ) : Set ℂ :=
  {z | a-ε<z.re ∧ z.re<b+ε ∧ 0<z.im ∧ z.im<ε}

def ambientBankCertificate (D : ℕ → ℂ) (a b : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ,
    D k∈ambientBankStrip a b (1/((m:ℝ)+1)) → |f (D k)|≤1/((n:ℝ)+1)

theorem ambient_bank_certificate_measurable_at_probes {Y : Type} [MeasurableSpace Y] {a b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : Y × ℂ → ℝ} (D : ℕ → ℂ)
    (hf : ∀ k, Measurable (fun y => f (y,D k))) :
    MeasurableSet {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))} := by
  have hm (m k : ℕ) : MeasurableSet {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))} := by
    unfold ambientBankStrip
    exact (measurableSet_lt (ha.sub_const _) measurable_const).inter
      ((measurableSet_lt measurable_const (hb.add_const _)).inter
        ((measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_const (a:=(D k).im))).inter
          (measurableSet_lt (measurable_const (a:=(D k).im)) measurable_const)))
  have hc (n m k : ℕ) : MeasurableSet {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
      |f (y,D k)|≤1/((n:ℝ)+1)} := by
    have hbound : MeasurableSet {y | |f (y,D k)|≤1/((n:ℝ)+1)} :=
      measurableSet_le ((continuous_abs.measurable.comp (hf k))) measurable_const
    have he : {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
        |f (y,D k)|≤1/((n:ℝ)+1)} =
        {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))}ᶜ ∪
          {y | |f (y,D k)|≤1/((n:ℝ)+1)} := by
      ext y
      simp only [mem_setOf_eq,mem_union,mem_compl_iff]
      tauto
    rw [he]
    exact (hm m k).compl.union hbound
  have he : {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))}=
    ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
      |f (y,D k)|≤1/((n:ℝ)+1)} := by
    ext y
    simp [ambientBankCertificate]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter (hc n m)

theorem ambient_bank_certificate_measurable {Y : Type} [MeasurableSpace Y] {a b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : Y × ℂ → ℝ} (hf : Measurable f) (D : ℕ → ℂ) :
    MeasurableSet {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))} :=
  ambient_bank_certificate_measurable_at_probes ha hb D (fun _ => hf.comp (measurable_id.prodMk measurable_const))

theorem ambient_bank_uniform_bound_of_limits {a b : ℝ} (hab : a≤b) {f : ℂ → ℝ}
    (hlim : ∀ x∈Icc a b, Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ∀ n : ℕ, ∃ m : ℕ, ∀ z∈ambientBankStrip a b (1/((m:ℝ)+1)), |f z|≤1/((n:ℝ)+1) := by
  intro n
  let ε := 1/((n:ℝ)+1)
  have hε : 0<ε := by positivity
  let K : Set ℂ := Complex.ofReal '' Icc a b
  let O := ⋃ (x : ℝ) (_ : x∈Icc a b) (r : ℝ) (_ : ∀ z∈ball (x:ℂ) r∩H, |f z|≤ε), ball (x:ℂ) r
  have hKO : K⊆O := by
    rintro _ ⟨x,hx,rfl⟩
    have hh : {z | |f z|≤ε}∈𝓝[H] (x:ℂ) := by
      have h := (hlim x hx).eventually (Icc_mem_nhds (neg_lt_zero.2 hε) hε)
      exact h.mono fun z hz => abs_le.2 hz
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.1 hh
    exact mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨hx,mem_iUnion.2 ⟨r,mem_iUnion.2 ⟨hsub,mem_ball_self hr⟩⟩⟩⟩
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨δ,hδ,hδsub⟩ := ((isCompact_Icc : IsCompact (Icc a b)).image Complex.continuous_ofReal).exists_thickening_subset_open hO hKO
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0<δ/2 from half_pos hδ)
  refine ⟨m,fun z hk => ?_⟩
  let x := max a (min z.re b)
  have hx : x∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hzx : |z.re-x|<1/((m:ℝ)+1) := by
    unfold x
    rcases le_total z.re a with h|h
    · rw [min_eq_left (h.trans hab),max_eq_left h,abs_of_nonpos (sub_nonpos.2 h)]
      have h := hk.1
      change a-1/((m:ℝ)+1)<z.re at h
      linarith
    · rcases le_total z.re b with h'|h'
      · rw [min_eq_left h',max_eq_right h,sub_self,abs_zero]
        positivity
      · rw [min_eq_right h',max_eq_right hab,abs_of_nonneg (sub_nonneg.2 h')]
        have h := hk.2.1
        change z.re<b+1/((m:ℝ)+1) at h
        linarith
  have him : |z.im|<1/((m:ℝ)+1) := by
    rw [abs_of_pos (show 0<z.im from hk.2.2.1)]
    exact hk.2.2.2
  have hdist : dist z (x:ℂ)<δ := by
    rw [dist_eq_norm]
    have he := Complex.norm_le_abs_re_add_abs_im (z-(x:ℂ))
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at he
    linarith
  have hzO := hδsub (Metric.mem_thickening_iff.2 ⟨(x:ℂ),⟨x,hx,rfl⟩,hdist⟩)
  obtain ⟨x',hx',r,hr,hmem⟩ := by
    simpa only [O,mem_iUnion] using hzO
  exact hr z ⟨hmem,hk.2.2.1⟩

theorem ambient_bank_certificate_of_limits (D : ℕ → ℂ) {a b : ℝ} (hab : a≤b) {f : ℂ → ℝ}
    (hlim : ∀ x∈Icc a b, Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) : ambientBankCertificate D a b f := by
  intro n
  obtain ⟨m,hm⟩ := ambient_bank_uniform_bound_of_limits hab hlim n
  exact ⟨m,fun k => hm (D k)⟩

theorem ambient_bank_limits_of_certificate {D : ℕ → ℂ} (hD : DenseRange D)
    {a b : ℝ} {f : ℂ → ℝ} (hcert : ambientBankCertificate D a b f)
    {x : ℝ} (hx : x∈Icc a b) {U : Set ℂ} (hU : IsOpen U) (hxU : (x:ℂ)∈U)
    (hcont : ContinuousOn f (U∩H)) :
    Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := hcert n
  let S := ambientBankStrip a b (1/((m:ℝ)+1))
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)))
  have hSH : S⊆H := fun z hz => hz.2.2.1
  have hS' : S∩U⊆closure ((S∩U)∩range D) := hD.open_subset_closure_inter (hS.inter hU)
  have hbound : ∀ z∈S∩U, |f z|≤1/((n:ℝ)+1) := by
    have hSub : S∩U⊆U∩H := fun z hz => ⟨hz.2,hSH hz.1⟩
    intro z hz
    have hh : EqOn (fun z => max (|f z|-1/((n:ℝ)+1)) 0) (fun _ => (0:ℝ)) ((S∩U)∩range D) := by
      rintro _ ⟨hz,⟨k,rfl⟩⟩
      exact max_eq_right (sub_nonpos.2 (hm k hz.1))
    have hc : ContinuousOn (fun z => max (|f z|-1/((n:ℝ)+1)) 0) (S∩U) :=
      continuous_max.comp_continuousOn (((hcont.mono hSub).abs.sub continuousOn_const).prodMk continuousOn_const)
    have hread := hh.of_subset_closure hc continuousOn_const inter_subset_left hS' hz
    exact sub_nonpos.1 (le_max_left _ _ |>.trans_eq hread)
  have hxstrip : {z : ℂ | a-1/((m:ℝ)+1)<z.re ∧ z.re<b+1/((m:ℝ)+1) ∧ z.im<1/((m:ℝ)+1)} ∈ 𝓝 (x:ℂ) := by
    apply ((isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const))).mem_nhds
    have hpos : 0<(1:ℝ)/((m:ℝ)+1) := by positivity
    change a-1/((m:ℝ)+1)<(x:ℂ).re ∧ (x:ℂ).re<b+1/((m:ℝ)+1) ∧ (x:ℂ).im<1/((m:ℝ)+1)
    exact ⟨by simpa only [ofReal_re] using (sub_lt_self _ hpos).trans_le hx.1,
      by simpa only [ofReal_re] using hx.2.trans_lt (lt_add_of_pos_right _ hpos),by simpa only [ofReal_im] using hpos⟩
  have hxU' : U∈𝓝[H] (x:ℂ) := nhdsWithin_le_nhds (hU.mem_nhds hxU)
  filter_upwards [nhdsWithin_le_nhds hxstrip,self_mem_nhdsWithin,hxU'] with z hz hzH hzU
  have hzS : z∈S := ⟨hz.1,hz.2.1,hzH,hz.2.2⟩
  rw [Real.dist_eq,sub_zero]
  exact (hbound z ⟨hzS,hzU⟩).trans_lt hn

end IGBlueprint.Lib.N4_1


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

#print axioms IGBlueprint.Lib.N4_1.ambient_physical_bank_grid_measurable
#print axioms IGBlueprint.Lib.N4_1.ambient_physical_bank_grid_of_limits
#print axioms IGBlueprint.Lib.N4_1.ambient_physical_pair_grid_bound
#print axioms IGBlueprint.Lib.N4_1.ambient_bank_uniform_bound_of_limits
