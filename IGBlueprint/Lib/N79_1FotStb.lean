import IGBlueprint.Lib.N79_1FotLog
import IGBlueprint.Lib.N29_11FinLog
import IGBlueprint.Lib.N23_1HarmonicMultiple
import IGBlueprint.Lib.N55_1FinHrm

/-!
# Node 79.1, second line: the contacts of a plane line with the stub of another line

`stub_null`: let the contacts of all lifts of `e₁`, `e₂` have harmonic measure zero from both sides of the lifts of `e₁`. Then almost no point of the boundary of the
outer domain of `e₁` at the time `T` is on `e₂`, apart from the points which `e₁` visits after `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine exp_deck exp_tipLog)
open IGBlueprint.Lib.N29_11Fin (line line_deck logProps properLine gen_of_nice)

variable {e₁ e₂ : PlaneRay}

/-- A curve as a passage; the other fields do not matter. -/
def psg (f : ℝ → ℂ) : Passage := ⟨univ, f, fun _ _ => 0, 0⟩

/-- The contacts of two lines, on all sheets, are not seen from the sides of the first one. -/
def Unseen (e₁ e₂ : PlaneRay) : Prop :=
  ∀ i j : ℤ, (psg (line e₁ i)).harmonicNull (range (line e₁ i) ∩ range (line e₂ j))

theorem closed_line {f : ℝ → ℂ} (h : ProperLine f) : IsClosed (range f) := by
  rw [← isOpen_compl_iff, ← h.sides'.2.2.2.1]; exact h.sides'.1.union h.sides'.2.1

theorem exp_line {e : PlaneRay} (h : Nice e) (i : ℤ) (t : ℝ) : Complex.exp (line e i t) = e.η t := by
  have hl := logProps h
  unfold line
  rw [exp_deck, exp_tipLog (hl.tip t) (hl.ne t)]

/-- A logarithm of a point of the line is on a lift. -/
theorem on_line {e : PlaneRay} (h : Nice e) {w : ℂ} {t : ℝ} (hw : Complex.exp w = e.η t) : ∃ i : ℤ, w ∈ range (line e i) := by
  rw [← exp_line h 0 t] at hw
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
  refine ⟨n, t, ?_⟩
  rw [line_deck, hn]; unfold deck fullTurn; push_cast; ring

theorem closed_tail (h1 : Nice e₁) (hg : e₁.generated) (T : ℝ) : IsClosed (e₁.η '' Ici T) := by
  have hη : Continuous e₁.η := N24_5.continuous_η_of_generated hg
  refine isClosed_iff_clusterPt.2 fun z hz => ?_
  have h3 : ∀ᶠ t in atTop, ‖z‖ + 1 < ‖e₁.η t‖ := (tendsto_norm_cobounded_atTop.comp h1.top).eventually_gt_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 h3
  have h4 : IsClosed (e₁.η '' Icc T M) := (isCompact_Icc.image hη).isClosed
  have h5 : z ∈ closure (e₁.η '' Icc T M) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨_, ⟨t, ht, rfl⟩, h6⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hz) (min ε 1) (lt_min hε one_pos)
    refine ⟨_, ⟨t, ⟨ht, not_lt.1 fun h7 => ?_⟩, rfl⟩, h6.trans_le (min_le_left _ _)⟩
    have h8 := hM t h7.le
    have h9 : ‖e₁.η t‖ ≤ ‖z‖ + dist z (e₁.η t) := by
      rw [dist_eq_norm]
      calc ‖e₁.η t‖ = ‖z - (z - e₁.η t)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [h6.trans_le (min_le_right ε 1)]
  exact image_mono Icc_subset_Ici_self (h4.closure_eq ▸ h5)

theorem stub_null (h1 : Nice e₁) (h2 : Nice e₂) (hg : e₁.generated) (hu : Unseen e₁ e₂) (T : ℝ) :
    volume {θ : ℝ | e₁.inv T (cpt θ) ∈ pt '' range e₂.η ∧ e₁.inv T (cpt θ) ∉ pt '' (e₁.η '' Ici T)} = 0 := by
  have hl1 := logProps h1
  have hl2 := logProps h2
  set g := e₁.inv T with hgd
  have hX : Extended g disc (e₁.domain T) := (N24_5Ray.atTip_of_generated hg T).1.1
  have hC := (N23_1.prefix_continuum hg T (hl1.ne T)).1.isClosed
  have hU : IsComp (pt '' e₁.trace T)ᶜ (e₁.domain T) := ⟨pole, fun ⟨z, _, he⟩ => OnePoint.coe_ne_infty z he, rfl⟩
  refine measure_null_of_locally_null _ fun θ₀ hθ₀ => ?_
  obtain ⟨⟨z₀, ⟨u₀, hu₀⟩, hz₀⟩, hn₀⟩ := hθ₀
  have hz0 : z₀ ≠ 0 := hu₀ ▸ hl2.ne u₀
  have hzn : z₀ ∉ e₁.η '' Ici T := fun h => hn₀ (hz₀ ▸ mem_image_of_mem pt h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (closed_tail h1 hg T).isOpen_compl z₀ hzn
  obtain ⟨δ, hδ0, φ, hφc, hφd, hφi, hin, hdom⟩ := log_chart hX hz0 hz₀ hε
  have hoff : ∀ i : ℤ, ∀ w ∈ box δ δ, φ w ∉ range (line e₁ i) := fun i w hw ⟨t, ht⟩ => by
    have h3 : e₁.η t = Complex.exp (φ w) := by rw [← exp_line h1 i t, ht]
    rcases le_total T t with h5 | h5
    · exact hball (hin w (box_sub hw)).2 ⟨t, h5, h3⟩
    · have h6 := hdom w hw
      obtain ⟨x, hx, he⟩ := hU
      rw [he] at h6
      exact connectedComponentIn_subset _ _ h6 (mem_image_of_mem pt (mem_insert_of_mem _ ⟨t, h5, h3⟩))
  have hconn : IsPreconnected (box δ δ) := by
    have h3 : Convex ℝ (box δ δ) := by
      rw [show box δ δ = (Complex.reLm ⁻¹' Ioo 0 δ) ∩ (Complex.imLm ⁻¹' Ioo (-δ) δ) by ext w; simp [box, abs_lt]]
      exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
    exact h3.isPreconnected
  have hside : ∀ i : ℤ, φ '' box δ δ ⊆ (psg (line e₁ i)).above ∨ φ '' box δ δ ⊆ (psg (line e₁ i)).below := fun i => by
    have h3 := (properLine h1 i).sides'
    refine (hconn.image φ hφd.continuousOn).subset_or_subset h3.1 h3.2.1 h3.2.2.1 ?_
    have h4 : (psg (line e₁ i)).above ∪ (psg (line e₁ i)).below = (range (line e₁ i))ᶜ := h3.2.2.2.1
    rintro _ ⟨w, hw, rfl⟩; rw [h4]; exact hoff i w hw
  have hnull : volume (⋃ i : ℤ, ⋃ j : ℤ, {t : ℝ | |t| < δ ∧ φ (-(t * Complex.I)) ∈ range (line e₁ i) ∩ range (line e₂ j)}) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j =>
      box_null hδ0 hδ0 hφc hφd hφi ((closed_line (properLine h1 i)).inter (closed_line (properLine h2 j))) (hu i j) (hside i)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds θ₀ hδ0), measure_mono_null (fun θ hθ => ?_) ((measure_preimage_add_right volume (-θ₀) _).trans hnull)⟩
  obtain ⟨⟨⟨_, ⟨u, rfl⟩, hu'⟩, hn⟩, hb⟩ := hθ
  have ht : |θ - θ₀| < δ := by simpa [Real.dist_eq] using hb
  have hw : -(((θ - θ₀ : ℝ) : ℂ) * Complex.I) ∈ cbox δ δ := ⟨by simp [hδ0.le], by simpa [abs_sub_comm] using ht.le⟩
  have hmθ : cis θ₀ * Complex.exp (- -(((θ - θ₀ : ℝ) : ℂ) * Complex.I)) = cis θ := by
    show cis θ₀ * Complex.exp (- -(((θ - θ₀ : ℝ) : ℂ) * Complex.I)) = cis θ
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hval : pt (e₂.η u) = pt (Complex.exp (φ (-(((θ - θ₀ : ℝ) : ℂ) * Complex.I)))) := by rw [← (hin _ hw).1, hmθ]; exact hu'
  have hval' := OnePoint.coe_injective hval
  have h3 : g (cpt θ) ∈ pt '' e₁.trace T := ArcNonconstancy.mapsTo_of_isComp hC hU hX (SectorSeparation.cpt_mem_unitCircle θ)
  rw [← hu'] at h3
  obtain ⟨y, hy, he⟩ := h3
  have he' := OnePoint.coe_injective he
  obtain ⟨u', -, hu''⟩ := (mem_insert_iff.1 hy).resolve_left fun h => hl2.ne u (he'.symm.trans h)
  obtain ⟨i, hi⟩ := on_line h1 (w := φ (-(((θ - θ₀ : ℝ) : ℂ) * Complex.I))) (t := u') (by rw [← hval', ← he', hu''])
  obtain ⟨j, hj⟩ := on_line h2 (w := φ (-(((θ - θ₀ : ℝ) : ℂ) * Complex.I))) (t := u) hval'.symm
  rw [mem_preimage, ← sub_eq_add_neg]
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ht, hi, hj⟩⟩

end IGBlueprint.Lib.N79_1Fot
