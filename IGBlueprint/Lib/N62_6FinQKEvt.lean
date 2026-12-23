import IGBlueprint.Lib.N62_6FinQKPkt

/-!
# Node 62.6, the corner of a pocket: the events

* `Til K L`: at some time in `K`, and in `L` until then; it is closed for closed `K`, `L`.
* `Nea y F c d`: the curve `d`, moved by `y`, meets `c`, and stays in `F` until then. `Bnd G F e`: the curve `e` visits `G` and stays in `F` until then. Both are
  measurable for closed sets.
* `near_det`: when `d` follows the path `e` of the field of a pocket, `e` escapes through the flank and stays in a ball until then, and the chart maps this ball into `F`,
  then `Nea` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin.Qk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

/-! ### Closed events -/

/-- In `K` at some time, in `L` until then. -/
def Til {X : Type} (K L : Set (X × I)) : Set X := {x | ∃ t : I, (x, t) ∈ K ∧ ∀ r : I, r ≤ t → (x, r) ∈ L}

theorem isClosed_til {X : Type} [TopologicalSpace X] {K L : Set (X × I)} (hK : IsClosed K) (hL : IsClosed L) : IsClosed (Til K L) := by
  have e : Til K L = Prod.fst '' (K ∩ ⋂ r : I, (fun z : X × I => (z.1, min r z.2)) ⁻¹' L) := by
    ext x; constructor
    · rintro ⟨t, h1, h2⟩
      exact ⟨(x, t), ⟨h1, mem_iInter.2 fun r => h2 _ (min_le_right _ _)⟩, rfl⟩
    · rintro ⟨⟨x', t⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨t, h1, fun r hr => ?_⟩
      have h3 : (x', min r t) ∈ L := mem_iInter.1 h2 r
      rwa [min_eq_left hr] at h3
  rw [e]
  refine isClosedMap_fst_of_compactSpace _ (hK.inter (isClosed_iInter fun r => hL.preimage ?_))
  exact continuous_fst.prodMk (continuous_const.min continuous_snd)

/-- The curve `d`, moved by `y`, meets `c`, and stays in `F` until then. -/
def Nea (y : ℝ) (F : Set Sph) (c d : Curve) : Prop := ∃ t : I, translate y (d.rep t) ∈ range c.rep ∧ ∀ r : I, r ≤ t → translate y (d.rep r) ∈ F

theorem measurableSet_nea (y : ℝ) {F : Set Sph} (hF : IsClosed F) : MeasurableSet {z : Curve × Curve | Nea y F z.1 z.2} := by
  have hct := N5_2.continuous_translate (y : ℂ)
  have hev : Continuous fun z : ((RawCurve × RawCurve) × I) × I => z.1.1.1 z.2 :=
    (continuous_fst.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
  have hev' : Continuous fun z : (RawCurve × RawCurve) × I => translate y (z.1.2 z.2) :=
    hct.comp ((continuous_snd.comp continuous_fst).eval continuous_snd)
  have hK : IsClosed {z : (RawCurve × RawCurve) × I | translate y (z.1.2 z.2) ∈ range z.1.1} := by
    have e : {z : (RawCurve × RawCurve) × I | translate y (z.1.2 z.2) ∈ range z.1.1} =
        Prod.fst '' {z : ((RawCurve × RawCurve) × I) × I | z.1.1.1 z.2 = translate y (z.1.1.2 z.1.2)} := by
      ext z; constructor
      · rintro ⟨s, hs⟩; exact ⟨(z, s), hs, rfl⟩
      · rintro ⟨⟨z', s⟩, hs, rfl⟩; exact ⟨s, hs⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hev (hev'.comp continuous_fst))
  have hrep : Measurable fun z : Curve × Curve => (z.1.rep, z.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  exact hrep (isClosed_til hK (hF.preimage hev')).measurableSet

/-- The curve `e` visits `G`, and stays in `F` until then. -/
def Bnd (G F : Set Sph) (e : Curve) : Prop := ∃ t : I, e.rep t ∈ G ∧ ∀ r : I, r ≤ t → e.rep r ∈ F

theorem measurableSet_bnd {G F : Set Sph} (hG : IsClosed G) (hF : IsClosed F) : MeasurableSet {e : Curve | Bnd G F e} := by
  have hev : Continuous fun z : RawCurve × I => z.1 z.2 := continuous_fst.eval continuous_snd
  exact CurveRepMeasurable.measurable_rep (isClosed_til (hG.preimage hev) (hF.preimage hev)).measurableSet

/-- The closed ball of radius `R` in the sphere. -/
def bal (R : ℝ) : Set Sph := pt '' closedBall (0:ℂ) R

theorem isClosed_bal (R : ℝ) : IsClosed (bal R) := ((isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe).isClosed

/-- **A curve which escapes stays in some ball until then.** -/
theorem exists_bnd {s : Side} {ρ : ℝ} {e : Curve} (h : Esc s ρ e) : ∃ n : ℕ, Bnd (flk s ρ) (bal n) e := by
  obtain ⟨t, ⟨x, hx, hxe⟩, hbef⟩ := h
  have ht : e.rep t ∈ flk s ρ := by rw [hxe]; exact realPt_mem_flk.2 hx.le
  have hK : IsCompact (e.rep '' Iic t) := isClosed_Iic.isCompact.image e.rep.continuous
  have hcov : e.rep '' Iic t ⊆ ⋃ n : ℕ, pt '' ball (0:ℂ) n := by
    rintro _ ⟨r, hr, rfl⟩
    have h1 : e.rep r ≠ pole := by
      rcases (show r ≤ t from hr).lt_or_eq with h1 | rfl
      · intro h2; exact hbef r h1 (h2 ▸ mem_insert _ _)
      · rw [hxe]; exact OnePoint.coe_ne_infty _
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.2 ⟨n, z, mem_ball_zero_iff.2 hn, hz⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) hcov
    (directed_of_isDirected_le fun i j hij => image_mono (ball_subset_ball (by exact_mod_cast hij)))
  exact ⟨n, t, ht, fun r hr => image_mono ball_subset_closedBall (hn (mem_image_of_mem _ hr))⟩

theorem bnd_mono {G : Set Sph} {e : Curve} {R R' : ℝ} (h : R ≤ R') (H : Bnd G (bal R) e) : Bnd G (bal R') e := by
  obtain ⟨t, h1, h2⟩ := H
  exact ⟨t, h1, fun r hr => image_mono (closedBall_subset_closedBall h) (h2 r hr)⟩

/-! ### The second curve near the entry -/

variable {p : Pocket} {c : Curve}

/-- Before the escape the path is in the image of the disc. -/
theorem esc_in (hσ : p.side.sign * p.side.sign = 1) {ρ : ℝ} (hρ : 0 < ρ) {e : Curve} (he : e.trace ⊆ closure half) {t' : I}
    (hbef : ∀ r : I, r < t' → e.rep r ∉ flk p.side.opp ρ) :
    ∀ t ∈ Ico (0:ℝ) t', ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe p.side.sign ρ z) := by
  intro t ht
  have htI : t ∈ I := ⟨ht.1, ht.2.le.trans t'.2.2⟩
  have h1 : e.run t ∉ flk p.side.opp ρ := by
    rw [show e.run t = e.rep ⟨t, htI⟩ from N17_2Chart.run_coe e ⟨t, htI⟩]
    exact hbef ⟨t, htI⟩ ht.2
  rcases closure_half_cases (he ⟨t, htI, rfl⟩) with h | ⟨ζ, hζ, h⟩
  · exact absurd (by rw [h]; exact mem_insert _ _) h1
  · have h2 : ζ + ((p.side.sign * ρ : ℝ) : ℂ) ∈ openSide p.side := by
      rcases hζ.lt_or_eq with h0 | h0
      · left; simpa using h0
      · right
        refine ⟨by simp [← h0], ?_⟩
        have h3 : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
        rw [h, h3] at h1
        have h4 : ¬ ρ ≤ p.side.opp.sign * ζ.re := fun h5 => h1 (realPt_mem_flk.2 h5)
        rw [N5_2Fin.opp_sign] at h4
        rw [Complex.add_re, Complex.ofReal_re, mul_add, ← mul_assoc, hσ, one_mul]
        linarith
    obtain ⟨z, hz, hz0, hz1⟩ := koe_surj hσ hρ h2
    exact ⟨z, hz, hz0, by rw [h, add_right_cancel hz1]⟩

theorem range_trace (c : Curve) : c.trace = range c.rep := by
  ext q; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, N17_2Chart.run_coe c t⟩

/-- **The second curve meets the holder near the entry.** -/
theorem near_det (hp : p.ofChord c) {y₀ R : ℝ} {F : Set Sph} {e d : Curve} (he0 : e.run 0 = pt 0) (he : e.trace ⊆ closure half)
    (hesc : Esc p.side.opp 1 e) (hbnd : Bnd (flk p.side.opp 1) (bal R) e) (hfol : ∀ m, Follows p 1 y₀ e d (rad 1 m))
    (hF : ∀ z : ℂ, pt z ∈ closure half → ‖z‖ ≤ R + 1 → p.chart (pt z) ∈ F) : Nea y₀ F c d := by
  obtain ⟨t', ⟨x, hx, hxe⟩, hbef⟩ := hesc
  obtain ⟨t₁, h1, h2⟩ := hbnd
  have hle : t' ≤ t₁ := not_lt.1 fun h => hbef _ h h1
  have hσ := N5_2Fin.sign_sq' p.side
  have hrun : ∀ t : I, e.run t = e.rep t := N17_2Chart.run_coe e
  have hxe' : e.run t' = realPt x := by rw [hrun, hxe]
  have hτ0 : 0 < (t' : ℝ) := by
    refine lt_of_le_of_ne t'.2.1 fun h => ?_
    rw [← h, he0] at hxe'
    have h1 : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective hxe'
    have h2 : x = 0 := by exact_mod_cast h1.symm
    rw [h2, mul_zero] at hx
    linarith
  obtain ⟨s, hs, hse, hsb⟩ := N6_3Fin.reach_point (y₀ := y₀) hp one_pos (rad_mono one_pos) (fun x hx => rad_exists hx) he hτ0 t'.2
    (esc_in hσ one_pos he hbef) hfol
  have habs : ‖((p.side.sign * 1 : ℝ) : ℂ)‖ = 1 := by
    rw [mul_one, Complex.norm_real, Real.norm_eq_abs]; cases p.side <;> simp [Side.sign]
  -- the images of the followed part lie in `F`
  have hin : ∀ u ∈ Icc (0:ℝ) t', p.chart (translate (p.side.sign * 1 : ℝ) (e.run u)) ∈ F := by
    intro u hu
    have huI : u ∈ I := ⟨hu.1, hu.2.trans t'.2.2⟩
    have h3 : e.run u = e.rep ⟨u, huI⟩ := hrun ⟨u, huI⟩
    obtain ⟨z, hz, hze⟩ := h2 ⟨u, huI⟩ (le_trans hu.2 hle)
    rw [← h3] at hze
    have h4 := N5_2L.translate_closure (Complex.ofReal_im (p.side.sign * 1)) (he ⟨u, huI, rfl⟩)
    rw [← hze] at h4 ⊢
    refine hF _ h4 ((norm_add_le _ _).trans ?_)
    rw [habs]; linarith [mem_closedBall_zero_iff.1 hz]
  have hdr : ∀ t : I, d.run t = d.rep t := N17_2Chart.run_coe d
  refine ⟨⟨s, hs⟩, ?_, fun r hr => ?_⟩
  · -- the end is on the holder
    rw [← hdr, ← range_trace, hse, hxe']
    have h3 : translate (p.side.sign * 1 : ℝ) (realPt x) = realPt (x + p.side.sign * 1) := by
      show pt _ = pt _
      congr 1; push_cast; ring
    have h4 : p.chart (realPt (x + p.side.sign * 1)) ∈ bank p.chart p.side.opp := by
      refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
      show 0 < p.side.opp.sign * (x + p.side.sign * 1)
      rw [N5_2Fin.opp_sign] at hx ⊢
      linarith [hσ]
    rw [h3]
    rw [hp.2.2.2.2.2.2.2.1] at h4
    obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 h4
    exact ⟨τ, ⟨hp.1.trans hτ.1.le, hτ.2.le.trans hp.2.2.1⟩, hτe⟩
  · rw [← hdr]
    rcases (show (r:ℝ) ≤ s from hr).lt_or_eq with h | h
    · obtain ⟨u', hu', hue⟩ := hsb r ⟨r.2.1, h⟩
      rw [hue]; exact hin u' ⟨hu'.1, hu'.2.le⟩
    · rw [h, hse]; exact hin _ ⟨hτ0.le, le_rfl⟩

end IGBlueprint.Lib.N62_6Fin.Qk
