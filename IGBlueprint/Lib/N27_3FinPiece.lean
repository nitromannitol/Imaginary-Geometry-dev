import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N7_1Curve

/-!
# Node 27.3: equality of two pieces is one increasing change of time

For injective continuous passages the equality `a.piece s u = b.piece t v` of curves is the same as
an increasing homeomorphism of the time intervals which carries one position to the other
(`piece_of_follow`, `follow_of_piece`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- An increasing change of time between two arcs. -/
def Follow (α β : ℝ → ℂ) (s u t v : ℝ) :=
  ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc s u) ∧ StrictMonoOn σ (Icc s u) ∧ σ s = t ∧ σ u = v ∧
    ∀ r ∈ Icc s u, β (σ r) = α r

/-- The raw curve of an arc. -/
def arcRaw (α : ℝ → ℂ) (s u : ℝ) (h : s ≤ u) (hα : ContinuousOn α (Icc s u)) : RawCurve where
  toFun x := pt (α (s + (u - s) * x))
  continuous_toFun := by
    refine OnePoint.continuous_coe.comp (hα.comp_continuous (by fun_prop) fun x => ?_)
    have h1 := mul_nonneg (sub_nonneg.2 h) x.2.1
    have h2 := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.2 h)
    constructor <;> linarith

theorem piece_eq {a : Passage} {s u : ℝ} (h : s ≤ u) (hα : ContinuousOn a.pos (Icc s u)) :
    a.piece s u = Curve.ofRaw (arcRaw a.pos s u h hα) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

theorem affine_mem {s u x : ℝ} (h : s < u) (hx : x ∈ Icc s u) :
    (x - s) / (u - s) ∈ Icc (0 : ℝ) 1 ∧ s + (u - s) * ((x - s) / (u - s)) = x := by
  have h0 : 0 < u - s := sub_pos.2 h
  refine ⟨⟨div_nonneg (by linarith [hx.1]) h0.le, (div_le_one h0).2 (by linarith [hx.2])⟩, ?_⟩
  field_simp
  ring

theorem affine_mem' {s u : ℝ} (h : s < u) (x : unitInterval) : s + (u - s) * (x : ℝ) ∈ Icc s u := by
  have h1 := mul_nonneg (sub_pos.2 h).le x.2.1
  have h2 := mul_le_mul_of_nonneg_left x.2.2 (sub_pos.2 h).le
  constructor <;> linarith

theorem Follow.lt {α β : ℝ → ℂ} {s u t v : ℝ} (h : Follow α β s u t v) (hs : s < u) : t < v := by
  obtain ⟨σ, -, hm, rfl, rfl, -⟩ := h
  exact hm ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs

theorem Follow.maps {σ : ℝ → ℝ} {s u : ℝ} (hm : StrictMonoOn σ (Icc s u)) {r : ℝ}
    (hr : r ∈ Icc s u) : σ r ∈ Icc (σ s) (σ u) :=
  have hsu : s ≤ u := hr.1.trans hr.2
  ⟨hm.monotoneOn ⟨le_rfl, hsu⟩ hr hr.1, hm.monotoneOn hr ⟨hsu, le_rfl⟩ hr.2⟩

theorem piece_of_follow {a b : Passage} {s u t v : ℝ} (hs : s < u)
    (ha : ContinuousOn a.pos (Icc s u)) (hb : ContinuousOn b.pos (Icc t v))
    (h : Follow a.pos b.pos s u t v) : a.piece s u = b.piece t v := by
  have htv := h.lt hs
  obtain ⟨σ, hc, hm, rfl, rfl, he⟩ := h
  rw [piece_eq hs.le ha, piece_eq htv.le hb]
  let φ : unitInterval → unitInterval := fun x =>
    ⟨(σ (s + (u - s) * x) - σ s) / (σ u - σ s),
      (affine_mem htv (Follow.maps hm (affine_mem' hs x))).1⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact ((hc.comp_continuous (by fun_prop) fun x => affine_mem' hs x).sub continuous_const).div_const _
  have hφm : Monotone φ := fun x y hxy => by
    refine Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (sub_le_sub_right (hm.monotoneOn
      (affine_mem' hs x) (affine_mem' hs y) ?_) _) (sub_pos.2 htv).le)
    have := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ y from hxy) (sub_pos.2 hs).le
    linarith
  have h0 : φ 0 = 0 := Subtype.ext (by simp [φ])
  have h1 : φ 1 = 1 := Subtype.ext (by
    simp only [φ, Icc.coe_one, mul_one, add_sub_cancel]
    exact div_self (sub_pos.2 htv).ne')
  have hcomp := N5_2.matchCost_comp_zero (arcRaw b.pos (σ s) (σ u) htv.le hb) hφc hφm h0 h1
  have e : (arcRaw b.pos (σ s) (σ u) htv.le hb).comp ⟨φ, hφc⟩ = arcRaw a.pos s u hs.le ha := by
    refine ContinuousMap.ext fun x => ?_
    show pt (b.pos (σ s + (σ u - σ s) * ((σ (s + (u - s) * x) - σ s) / (σ u - σ s)))) =
      pt (a.pos (s + (u - s) * x))
    rw [(affine_mem htv (Follow.maps hm (affine_mem' hs x))).2, he _ (affine_mem' hs x)]
  rw [e] at hcomp
  exact Quot.sound hcomp

theorem arcRaw_injective {α : ℝ → ℂ} {s u : ℝ} (h : s < u) (hα : ContinuousOn α (Icc s u))
    (hi : InjOn α (Icc s u)) : Function.Injective (arcRaw α s u h.le hα) := by
  intro x y hxy
  have h1 : α (s + (u - s) * x) = α (s + (u - s) * y) := OnePoint.coe_injective hxy
  have h2 := hi (affine_mem' h x) (affine_mem' h y) h1
  have h3 : (u - s) * ((x : ℝ) - y) = 0 := by linarith
  exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_pos.2 h).ne'))

theorem follow_of_piece {a b : Passage} {s u t v : ℝ} (hs : s < u) (ht : t < v)
    (ha : ContinuousOn a.pos (Icc s u)) (hb : ContinuousOn b.pos (Icc t v))
    (hai : InjOn a.pos (Icc s u)) (hbi : InjOn b.pos (Icc t v))
    (h : a.piece s u = b.piece t v) : Follow a.pos b.pos s u t v := by
  rw [piece_eq hs.le ha, piece_eq ht.le hb] at h
  set p := arcRaw a.pos s u hs.le ha
  set q := arcRaw b.pos t v ht.le hb
  have hr : range p = range q := by
    have := congrArg Curve.trace h
    rwa [N15_3G1Cut.trace_ofRaw, N15_3G1Cut.trace_ofRaw] at this
  have hends : p 0 = q 0 ∧ p 1 = q 1 := by
    have h1 := congrArg Curve.start h
    have h2 := congrArg Curve.finish h
    rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at h1
    rw [N4_3Rep.finish_ofRaw, N4_3Rep.finish_ofRaw] at h2
    exact ⟨h1, h2⟩
  have hpi := arcRaw_injective hs ha hai
  have hqi := arcRaw_injective ht hb hbi
  have hex : ∀ x, ∃ y, q y = p x := fun x => by
    have : p x ∈ range q := hr ▸ mem_range_self x
    exact this
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [(q.continuous.isClosedEmbedding hqi).isEmbedding.continuous_iff]
    have e : q ∘ φ = p := funext hφ
    rw [e]
    exact p.continuous
  have hφ0 : φ 0 = 0 := hqi (by rw [hφ, hends.1])
  have hφ1 : φ 1 = 1 := hqi (by rw [hφ, hends.2])
  have hφm : StrictMono φ := by
    refine Continuous.strictMono_of_inj_boundedOrder hφc ?_ fun x y hxy =>
      hpi (by rw [← hφ x, ← hφ y, hxy])
    show φ 0 ≤ φ 1
    rw [hφ0, hφ1]
    exact zero_le_one
  let c : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one ((r - s) / (u - s))
  have hc : Continuous c := continuous_projIcc.comp (by fun_prop)
  have hcv : ∀ r ∈ Icc s u, (c r : ℝ) = (r - s) / (u - s) := fun r hr => by
    show ((projIcc 0 1 zero_le_one ((r - s) / (u - s)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem _ (affine_mem hs hr).1]
  refine ⟨fun r => t + (v - t) * φ (c r), by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : c x < c y := by
      rw [← Subtype.coe_lt_coe, hcv x hx, hcv y hy]
      exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 hs)
    have h2 := mul_lt_mul_of_pos_left (show ((φ (c x) : unitInterval) : ℝ) < φ (c y) from hφm h1)
      (sub_pos.2 ht)
    show t + (v - t) * φ (c x) < t + (v - t) * φ (c y)
    linarith
  · have : c s = 0 := Subtype.ext (by rw [hcv s ⟨le_rfl, hs.le⟩]; simp)
    simp [this, hφ0]
  · have : c u = 1 := Subtype.ext (by
      rw [hcv u ⟨hs.le, le_rfl⟩, div_self (sub_pos.2 hs).ne']; rfl)
    simp [this, hφ1]
  · intro r hr
    have h1 : b.pos (t + (v - t) * φ (c r)) = a.pos (s + (u - s) * c r) :=
      OnePoint.coe_injective (hφ (c r))
    show b.pos (t + (v - t) * φ (c r)) = a.pos r
    rw [h1, hcv r hr, (affine_mem hs hr).2]

/-- A shared outgoing piece starts with arbitrarily short common arcs. -/
theorem Follow.initial {α β : ℝ → ℂ} {s u t v : ℝ} (hs : s < u) (h : Follow α β s u t v) {ε : ℝ}
    (hε : 0 < ε) : ∃ u' ∈ Ioo s (s + ε), ∃ v' ∈ Ioo t (t + ε), u' ≤ u ∧ v' ≤ v ∧
      Follow α β s u' t v' := by
  obtain ⟨σ, hc, hm, rfl, rfl, he⟩ := h
  have hs₀ : s ∈ Icc s u := ⟨le_rfl, hs.le⟩
  have h1 : ∀ᶠ r in 𝓝[>] s, σ r < σ s + ε := by
    have h2 : Tendsto σ (𝓝[>] s) (𝓝 (σ s)) :=
      ((hc s hs₀).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)).mono_left
        (nhdsWithin_Ioc_eq_nhdsGT hs).ge
    exact h2 (gt_mem_nhds (by linarith))
  obtain ⟨r, h3, h4⟩ := (h1.and (Ioo_mem_nhdsGT (show s < min u (s + ε) from
    lt_min hs (by linarith)))).exists
  have h5 : r < u := h4.2.trans_le (min_le_left _ _)
  have h6 : r ∈ Icc s u := ⟨h4.1.le, h5.le⟩
  have h7 : Icc s r ⊆ Icc s u := Icc_subset_Icc le_rfl h5.le
  exact ⟨r, ⟨h4.1, h4.2.trans_le (min_le_right _ _)⟩, σ r, ⟨hm hs₀ h6 h4.1, h3⟩, h5.le,
    (Follow.maps hm h6).2, σ, hc.mono h7, hm.mono h7, rfl, rfl, fun x hx => he x (h7 hx)⟩

end IGBlueprint.Lib.N27_3Fin
