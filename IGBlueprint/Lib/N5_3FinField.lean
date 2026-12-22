import IGBlueprint.Lib.N5_3FinSplit
import IGBlueprint.Lib.N5_3FinHold
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N29_1LineArg
import InteractingSLE.Spec.Sec7.Lemma725RefFullDilField
import IGBlueprint.Lib.ExtWangWuLevelDil

/-! The field law in one pocket, and the path that its field determines. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

variable {σ : Side} {c y : Curve} {p q : Pocket} {k e b : ℝ} {w w₁ w₂ v : Word}

theorem ext_unique {f₁ f₂ : ℝ → ℝ} {S₁ S₂ : Set ℝ} {u₁ u₂ : ℂ → ℝ} (h₁ : S₁.Finite) (h₂ : S₂.Finite)
    (hu₁ : InteractingSLE.IsBoundedHarmonicExtension f₁ S₁ u₁)
    (hu₂ : InteractingSLE.IsBoundedHarmonicExtension f₂ S₂ u₂) {S : Set ℝ} (hS : S.Finite)
    (h : ∀ x ∉ S, f₁ x = f₂ x) : EqOn u₁ u₂ QuantumZipper.H := by
  have hfin := (h₁.union h₂).union hS
  refine EqOn.symm (InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hfin (g := f₂)
    ⟨hu₁.1, hu₁.2.1, fun x hx => ?_⟩ ⟨hu₂.1, hu₂.2.1, fun x hx => ?_⟩)
  · rw [← h x fun a => hx (Or.inr a)]
    exact hu₁.2.2 x fun a => hx (Or.inl (Or.inl a))
  · exact hu₂.2.2 x fun a => hx (Or.inl (Or.inr a))

theorem gffLaw_of_ext {μ : Measure HField} [IsProbabilityMeasure μ] {X : HField → HField}
    {f : ℝ → ℝ} {S T : Set ℝ} (hS : S.Finite) (hT : T.Finite)
    (h : InteractingSLE.IsGFFWithBoundaryData μ X f S) {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension f S u)
    (hv : ∀ x ∉ T, v.heights k x = f x) : μ.map X = v.field k := by
  have hm := N37_3.mean_spec k v
  have he := ext_unique hS (N5_3.marks_finite v) hu hm hT fun x hx => (hv x hx).symm
  refine N37_3.map_eq_gffLaw (N37_3.locInt_mean k v) ⟨inferInstance, h.1, ?_⟩
  have e1 : (fun (φ : HTest) ω => X ω φ - ∫ z, v.mean k z * φ z) =
      fun φ ω => X ω φ - ∫ z, u z * φ z := by
    funext φ ω
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · show v.mean k z * φ z = u z * φ z
      rw [he (φ.tsupport_subset hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [e1]
  exact h.2 u hu

/-- The two words of the task differ by the constant `e` on the boundary. -/
def Off (k e : ℝ) (w₁ w₂ : Word) : Prop :=
  ∀ x, x ∉ w₁.marks ∪ w₂.marks → w₂.heights k x = w₁.heights k x + e

theorem preimage_finite (hp : p.ofChord c) (w : Word) : (p.changes w).Finite := changes_finite hp w

/-- **The field of a pocket after the shift** is the field of the word which the pocket reads. -/
theorem pocket_field {μ : Measure HField} [IsProbabilityMeasure μ] (hl₁ : w₁.legal)
    (hw₂ : w₂.ordered) (hoff : Off k e w₁ w₂) (he : e = -(σ.sign * lam k * (2 + b)))
    (hF : PocketFields k w₁ c μ) (hp : p.ofChord c) (hs : p.side = σ) (hv : p.readsWord w₂ v b) :
    μ.map (fun h => p.inPocket k (shift h e)) = v.field k := by
  have h1 := N14_1.gff_boundary_shift (hF.1 p ⟨hp, Or.inr (Or.inl hl₁)⟩) e
  have h2 : (fun h => shift (p.inPocket k h) e) = fun h => p.inPocket k (shift h e) :=
    funext fun h => (N14_1.inPocket_shift hp k e h).symm
  rw [h2] at h1
  obtain ⟨-, u, ⟨hu1, ⟨C, hC⟩, hu3⟩, -⟩ := (N4_5PointMean.exists_pointMean hp k w₁)
  have hu : InteractingSLE.IsBoundedHarmonicExtension (fun x => p.pocketHeights w₁ k x + e)
      (p.changes w₁) fun z => u z + e :=
    ⟨fun z hz => (hu1 z hz).add (InnerProductSpace.harmonicAt_const _),
      ⟨C + |e|, fun z hz => (abs_add_le _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => (hu3 x hx).add_const e⟩
  refine gffLaw_of_ext (changes_finite hp w₁)
    (((changes_finite hp w₁).union (changes_finite hp w₂)).union (N5_3.marks_finite v)) h1 hu
    fun x hx => ?_
  have x1 : x ∉ p.changes w₁ := fun a => hx (Or.inl (Or.inl a))
  have x2 : x ∉ p.changes w₂ := fun a => hx (Or.inl (Or.inr a))
  rw [read_heights hp hw₂ hv (fun a => hx (Or.inr a)) x2]
  show _ = (if x ∈ p.side.ray then w₁.heights k (p.atReal x) else p.side.sign * lam k) + e
  split_ifs with h
  · exact hoff _ fun a => a.elim (fun a => x1 (Or.inr ⟨h, a⟩)) fun a => x2 (Or.inr ⟨h, a⟩)
  · rw [he, hs]; ring

theorem inPocket_transport (hp : p.ofChord c) (k : ℝ) :
    p.inPocket k = InteractingSLE.Chart.chartTransport (pc_conformal hp) 1 0 (-chi k) :=
  funext fun h => pullAdd_eq_pchart (pc_conformal hp) (pocket_facts hp).2.2.1
    (pocket_facts hp).2.2.2.2 (chi k) h

theorem measurable_shifted (hp : p.ofChord c) (k e : ℝ) :
    Measurable fun h : HField => p.inPocket k (shift h e) := by
  rw [inPocket_transport hp]
  exact (InteractingSLE.Chart.measurable_chartTransport _ 1 0 (-chi k)).comp
    (N25_2.measurable_add_fld _)

/-! ### Two charts of one disk -/

open InteractingSLE.Sec7.Lemma725RefFull (dilField)

theorem local_dilated {a : ℝ} (he : EqOn p.chart (q.chart ∘ dilation a) (closure half))
    {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    localCoord p.chart ζ = localCoord q.chart ((a:ℂ) * ζ) := by
  show value (p.chart (pt ζ)) = value (q.chart (pt _))
  rw [he (N6_1.pt_mem_closure_half' (le_of_lt hζ))]
  rfl

theorem chart_reverse {a : ℝ} (ha : 0 < a) (he : EqOn p.chart (q.chart ∘ dilation a) (closure half)) :
    EqOn q.chart (p.chart ∘ dilation a⁻¹) (closure half) := fun x hx => by
  show _ = p.chart (dilation a⁻¹ x)
  rw [he (N15_6P.dil_closure (inv_pos.2 ha) hx)]
  show _ = q.chart (dilation a (dilation a⁻¹ x))
  rw [PocketExist.dilation_inv ha]

/-- The dilated field as a pull-back. -/
theorem dilField_pull {a : ℝ} (ha : 0 < a) (hai : 0 < a⁻¹) (h : HField) :
    dilField hai h = pullAdd hWin (fun z => (a:ℂ) * z) (fun _ => 0) h := by
  have hane : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hi : InjOn (fun z : ℂ => (a:ℂ) * z) QuantumZipper.H := fun x _ y _ h => mul_left_cancel₀ hane h
  have hc : (pchart (fun z : ℂ => (a:ℂ) * z) fun _ => 0).IsConformal :=
    isConformal_pchart (by fun_prop) (fun ζ hζ => dil_H ha hζ) hi
  have h1 := pullAdd_eq_pchart hc hi continuousOn_const 0 h
  have h2 : (fun z : ℂ => -(0:ℝ) * (0:ℝ)) = fun _ => 0 := funext fun _ => by simp
  rw [h2] at h1
  rw [h1]
  ext φ
  rw [InteractingSLE.Chart.chartTransport_apply', InteractingSLE.Sec7.Lemma725RefFull.dilField_apply,
    InteractingSLE.Chart.pushTest_congr hc (InteractingSLE.Chart.isConformal_dilation hai)
      (fun w _ => by
        show w / ((a⁻¹ : ℝ) : ℂ) = a * w
        rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm]) φ]
  simp

theorem inPocket_dilated (hp : p.ofChord c) (hq : q.ofChord c) (hs : p.side = q.side) {a : ℝ}
    (ha : 0 < a) (hai : 0 < a⁻¹) (he : EqOn p.chart (q.chart ∘ dilation a) (closure half)) (h : HField) :
    p.inPocket k h = dilField hai (q.inPocket k h) := by
  have hl : ∀ ζ ∈ QuantumZipper.H, localCoord p.chart ζ = localCoord q.chart ((a:ℂ) * ζ) :=
    fun ζ hζ => local_dilated he hζ
  have harg : ∀ ζ ∈ QuantumZipper.H, p.arg ζ = q.arg ((a:ℂ) * ζ) := fun ζ hζ =>
    arg_transfer hq hp hs one_pos ha (fun ζ hζ => by rw [Complex.ofReal_one, one_mul, hl ζ hζ]) hζ
  have fq := pocket_facts hq
  have hane : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hc := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) fq.1 fq.2.2.1 fq.2.1
    (a := fun z => -chi k * q.arg z) (fq.2.2.2.2.const_mul _) (g := fun z => (a:ℂ) * z)
    (by fun_prop) (fun x _ y _ h => mul_left_cancel₀ hane h) (fun ζ hζ => dil_H ha hζ)
    (b := fun _ => 0) continuousOn_const h
  rw [dilField_pull ha hai, inPocket_eq, inPocket_eq]
  refine Eq.trans ?_ hc.symm
  exact N29_1.pullAdd_eqOn (U := hWin) (V := hWin) (fun ζ hζ => hl ζ hζ) (fun ζ hζ => by
    show -chi k * p.arg ζ = -chi k * q.arg ((a:ℂ) * ζ) + 0
    rw [harg ζ hζ, add_zero]) h

theorem branch_dilated (hc : Good c) (h : Pasted c y σ) (hp : p.ofChord c) (hq : q.ofChord c)
    (ht : q.side = σ) (hd : p.dom = q.dom) {a : ℝ} (ha : 0 < a)
    (he : EqOn p.chart (q.chart ∘ dilation a) (closure half)) :
    p.branch y = (q.branch y).map (dilation a⁻¹) := by
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  obtain ⟨hf, hl⟩ := times_of_dom hc hp hq hd
  have e1 : p.entry = q.entry := by rw [entry_eq hp, entry_eq hq, hf]
  have e2 : p.exit = q.exit := by rw [exit_eq hp, exit_eq hq, hl]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqc := chart_cont hq
  have hKi := hK.image_of_continuousOn hqc
  have hA : (y.between q.entry q.exit).trace ⊆ q.chart '' closure half := by
    rw [← (N6_6Branch.branch_geometry hq h.2.1 (h.2.2.2.1 q hq ht)).2.2.2.2]
    exact image_mono (branch_good h hq ht).2.2.2
  have hi := N14_1.continuousOn_inverseOn hK hqc hq.2.2.2.2.1.2
  have hm : MapsTo (InverseOn q.chart (closure half)) (q.chart '' closure half) (closure half) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [N6_6Branch.inverse_at hq hx]; exact hx
  rw [Pocket.branch, Pocket.branch, e1, e2, N17_2Chart.map_map hKi hK hA hi hm
    (N17_2Rev.continuous_dilation hai).continuousOn]
  refine N17_2Chart.map_congr hA ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' := N15_6P.dil_closure hai hx
  have e3 : q.chart x = p.chart (dilation a⁻¹ x) := chart_reverse ha he hx
  show _ = dilation a⁻¹ (InverseOn q.chart (closure half) (q.chart x))
  rw [N6_6Branch.inverse_at hq hx, e3, N6_6Branch.inverse_at hp hx']

/-- The path field pair of one chart gives the pair of any other chart of the same disk. -/
theorem path_transfer {ν : Measure (Curve × HField)} (hk : 0 < k) (hc : Good c)
    (hY : ∀ᵐ x ∂ν, Pasted c x.1 σ) (hp : p.ofChord c) (hq : q.ofChord c)
    (hs : p.side = σ) (ht : q.side = σ) (hd : p.dom = q.dom) (hv : q.readsWord w v b) (hl : v.legal)
    (h : PathOf k v ν (fun x => q.inPocket k x.2) (fun x => q.branch x.1)) :
    ∃ v' : Word, v'.ordered ∧ p.readsWord w v' b ∧
      PathOf k v' ν (fun x => p.inPocket k x.2) (fun x => p.branch x.1) := by
  obtain ⟨a, ha, he⟩ := same_disk hc hp hq hd
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have he' := chart_reverse ha he
  have hr := read_dilated (ht.trans hs.symm) hai he' hv
  refine ⟨N61_1.wdil a⁻¹ v, hr.1, hr, ?_⟩
  have hm : AEMeasurable (fun p : Curve × HField => (p.1.map (dilation a⁻¹), dilField hai p.2))
      (ν.map fun x => (q.branch x.1, q.inPocket k x.2)) :=
    (((N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation hai)).measurable.comp
      measurable_fst).prodMk ((InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField hai).comp
        measurable_snd)).aemeasurable
  have e : (fun x : Curve × HField => (p.branch x.1, p.inPocket k x.2)) =ᵐ[ν]
      (fun p : Curve × HField => (p.1.map (dilation a⁻¹), dilField hai p.2)) ∘
        fun x => (q.branch x.1, q.inPocket k x.2) := by
    filter_upwards [hY] with x hx
    show (p.branch x.1, p.inPocket k x.2) =
      ((q.branch x.1).map (dilation a⁻¹), dilField hai (q.inPocket k x.2))
    rw [branch_dilated hc hx hp hq ht hd ha he,
      inPocket_dilated hp hq (hs.trans ht.symm) ha hai he]
  refine ⟨(hm.comp_aemeasurable h.1).congr e.symm, ?_⟩
  rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable hm h.1, h.2]
  exact ExtWangWuLevel.paired_dil hk hl.1 hai

/-- The path read from the field graph is the path of the field. -/
theorem path_of_graph {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hk : 0 < k)
    (hv : v.ordered) {X : Ω → HField} (h : HasLawOn P X (v.field k)) :
    PathOf k v P X fun ω => graphPath k v (X ω) := by
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath hk hv
  have hΦ : Measurable fun g : HField => (graphPath k v g, g) := hGm.prodMk measurable_id
  refine ⟨hΦ.comp_aemeasurable h.1, ?_⟩
  have e1 : P.map (fun ω => (graphPath k v (X ω), X ω)) =
      (paired k v).map fun p => (graphPath k v p.2, p.2) := by
    have h1 := (AEMeasurable.map_map_of_aemeasurable (μ := P) hΦ.aemeasurable h.1).symm
    refine h1.trans ?_
    rw [h.2, ← N37_3.paired_snd hk hv, Measure.map_map hΦ measurable_snd]
    rfl
  rw [e1]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [hG] with p hp
  exact Prod.ext hp rfl

/-- The field determines the path. -/
theorem recovers_of_path {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hk : 0 < k)
    (hv : v.ordered) {X : Ω → HField} {Y : Ω → Curve} (h : PathOf k v P X Y) : Recovers P X Y := by
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath hk hv
  refine ⟨measurable_snd.comp_aemeasurable h.1, graphPath k v, hGm, ?_⟩
  rw [← h.2] at hG
  exact ae_of_ae_map h.1 hG

end IGBlueprint.Lib.N5_3Fin
