import IGBlueprint.Lib.N27_1_MouthCompare
import IGBlueprint.Lib.N27_1_TrialDisk

/-! Pieces 9.15 to 9.17 of node 27.1: the mouth chart is a flat corridor, its small trial
charts are ready banks, and the mouth frame fits the plan. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}
variable {r : Rc} {y : ℝ × PlaneRay} {M : Fld (ctr d)}
  {c : Frame d.b} {t : ℝ → ℝ} {f : Flattening}

theorem mouth_mem (z : ℂ) (s : ℝ) : z ∈ halfDisk s ↔ 0 < z.im ∧ ‖z‖ < s := by
  change (0 < z.im ∧ z ∈ Metric.ball (0 : ℂ) s) ↔ _
  rw [mem_ball_zero_iff]

theorem mouth_closure (s : ℝ) : closure (halfDisk s) ⊆ closedBall (0 : ℂ) s :=
  closure_minimal (fun z hz => mem_closedBall_zero_iff.2 ((mouth_mem z s).1 hz).2.le)
    Metric.isClosed_closedBall

theorem mouth_real {s x : ℝ} (hx : |x| < s) : (x : ℂ) ∈ closure (halfDisk s) := by
  have htend : Tendsto (fun e : ℝ => (x : ℂ) + (e : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h : Continuous (fun e : ℝ => (x : ℂ) + (e : ℂ) * Complex.I) := by fun_prop
    have h0 := h.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  have hgap : 0 < s - |x| := sub_pos.2 hx
  filter_upwards [Ioo_mem_nhdsGT hgap] with e he
  refine (mouth_mem _ _).2 ⟨by simpa using he.1, ?_⟩
  have h1 := norm_add_le (x : ℂ) ((e : ℂ) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos he.1] at h1
  exact lt_of_le_of_lt h1 (by linarith [he.2])

theorem mouth_region {s : ℝ} (hs : 0 < s) : IsRegion (halfDisk s) := by
  refine ⟨?_, ?_⟩
  · rw [← mouth_points s]
    exact (win (halfDisk s)).isOpen
  · have he : halfDisk s = {z : ℂ | 0 < z.im} ∩ Metric.ball (0 : ℂ) s := rfl
    rw [he]
    refine Convex.isConnected ((convex_halfSpace_im_gt 0).inter (convex_ball 0 s))
      ⟨((s/2 : ℝ) : ℂ) * Complex.I, by
        show 0 < (((s/2 : ℝ) : ℂ) * Complex.I).im
        simpa using half_pos hs, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hs).le]
    exact half_lt_self hs

theorem mouth_nhds {s x : ℝ} (hx : |x| < s) :
    𝓝[IGBlueprint.H] (x : ℂ) = 𝓝[halfDisk s] (x : ℂ) := by
  have hm : (x : ℂ) ∈ Metric.ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  exact nhdsWithin_restrict IGBlueprint.H hm Metric.isOpen_ball

theorem mouth_argOf {a s : ℝ} {q : ℂ} (hs : 0 < s) (h : ArgOf a q) : ArgOf a ((s : ℂ) * q) := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  push_cast
  rw [mul_assoc, ← h.2]

theorem mouthCorridor (hm : ReadsFinal k (ctr d) y M)
    (h : Mouth d k r y (hvalue M) c t f) :
    FlatCorridor d k y (hvalue M) c := by
  obtain ⟨hρ, hgd, _, hcut, hread, _, hx, _⟩ := h
  obtain ⟨hgc, hginj, _, hlift, _, _, htj, _, _, hbank⟩ := hread
  have hO : points (chartCorridor d c).outer = halfDisk (2*c.ρ) := mouth_points _
  have hB : points (chartCorridor d c).obs = halfDisk (3*c.ρ/2) := mouth_points _
  have h23 : halfDisk (2*c.ρ) ⊆ halfDisk (3*c.ρ) := mouth_disk_mono (by linarith)
  have hcon : ∀ x ∈ (chartCorridor d c).contacts, |x| ≤ 3*c.ρ/2 := by
    intro x hx
    change (x : ℂ) ∈ closure (points (chartCorridor d c).obs) at hx
    rw [hB] at hx
    have h1 := mouth_closure _ hx
    rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h1
  have hint : Ioo (-(3*c.ρ/2)) (3*c.ρ/2) ⊆ interior (chartCorridor d c).contacts := by
    refine interior_maximal (fun x hx => ?_) isOpen_Ioo
    change (x : ℂ) ∈ closure (points (chartCorridor d c).obs)
    rw [hB]
    exact mouth_real (abs_lt.2 hx)
  have hfit : (chartCorridor d c).fits (cutResidual (ctr d) y) := by
    refine ⟨hm.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hO]; exact mouth_region (by linarith)
    · rw [hO]; exact fun z hz => ((mouth_mem _ _).1 hz).1
    · rw [hB]; exact mouth_region (by linarith)
    · rw [hB]
      exact (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset isClosed_closure
        (mouth_closure _)
    · rw [hB, hO]
      rintro z ⟨hz, hzH⟩
      have h1 := mem_closedBall_zero_iff.1 (mouth_closure _ hz)
      exact (mouth_mem _ _).2 ⟨hzH, lt_of_le_of_lt h1 (by linarith)⟩
    · rw [hB, hO]; exact mouth_disk_mono (by linarith)
    · change (0 : ℝ) ≠ c.ρ/2
      exact (half_pos hρ).ne
    · change (0 : ℝ) ∈ interior (chartCorridor d c).contacts
      exact hint ⟨by linarith, by linarith⟩
    · change c.ρ/2 ∈ interior (chartCorridor d c).contacts
      exact hint ⟨by linarith, by linarith⟩
    · rw [hO]; exact hgd.mono h23
    · rw [hO]; exact hginj.mono (h23.trans subset_closure)
    · rw [hO]; exact hcut.mono_left h23
    · rw [hO]
      exact ⟨hlift.1.mono h23, fun z hz => hlift.2 z (h23 hz)⟩
    · intro x hxc
      have hxa := hcon x hxc
      refine ⟨c.ρ/4, by positivity, ?_, ?_⟩
      · rintro z ⟨hz, hzH⟩
        rw [hO]
        refine (mouth_mem _ _).2 ⟨hzH, ?_⟩
        rw [mem_ball, dist_eq_norm] at hz
        have h1 := norm_le_norm_sub_add z (x : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        linarith
      · intro s hs K hK hKc
        have hsa : |s| < 3*c.ρ := by
          rw [abs_le] at hxa
          exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hsJ : s ∈ Ioo (-(3*c.ρ)) (3*c.ρ) := abs_lt.1 hsa
        have hlt : t s < y.1 := (hx s hsJ).1
        have htr : chartOf d c (s : ℂ) ∈ y.2.trace y.1 := by
          rw [(htj s hsJ).2]
          change Complex.exp (y.2.tipLog (t s)) + 0 ∈ _
          rw [add_zero, hm.1.2.2.2.2.2.1 (t s) hlt.le]
          exact mem_insert_of_mem _ ⟨t s, hlt.le, rfl⟩
        have hnot : chartOf d c (s : ℂ) ∉ K := fun hmem => (interior_subset (hK hmem)).2 htr
        have hten : Tendsto (chartOf d c) (𝓝[IGBlueprint.H] (s : ℂ))
            (𝓝 (chartOf d c (s : ℂ))) := by
          rw [mouth_nhds hsa]
          exact (hgc _ (mouth_real hsa)).mono_left (nhdsWithin_mono _ subset_closure)
        exact hten.eventually (hKc.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨hfit, fun x hxc => ?_⟩
  have hxa := hcon x hxc
  refine ⟨c.ρ/4, by positivity, fun s hs => ?_⟩
  have hsa : |s| < 3*c.ρ := by
    rw [abs_le] at hxa
    exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [mouth_nhds hsa]
  exact hbank s (abs_lt.1 hsa)

theorem trialReady (hm : ReadsFinal k (ctr d) y M)
    (h : Mouth d k r y (hvalue M) c t f) {v : Ray}
    (hv : follows d k y v) (i : ℕ)
    (hi : MapsTo (c.aff i) (closure trialDisk) (closure (halfDisk (2*c.ρ)))) :
    let a := Passage.ray d.b.U (d.z 0) v k d.θ
    Disjoint (c.cap i '' trialDisk) (a.earlier y.1) ∧
      readyBank a y.1 d.e (c.cap i) (c.mark i) := by
  intro a
  obtain ⟨hρ, _, _, hcut, hread, _, hx, hside, _⟩ := h
  obtain ⟨_, _, hPL, _, _, htc, htj, hord, harg, _⟩ := hread
  obtain ⟨_, hvsub, hvpos, hvarg⟩ := hv
  have hys : 0 < c.ys i := c.pos i
  have haff : ∀ w : ℂ, c.aff i w = (c.xs i : ℂ) + (c.ys i : ℂ) * w := fun _ => rfl
  have haim : ∀ w : ℂ, (c.aff i w).im = c.ys i * w.im := by
    intro w
    rw [haff]
    simp
  have hainj : Function.Injective (c.aff i) := by
    intro z w he
    rw [haff, haff] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hys.ne') (add_left_cancel he)
  have hbound : ∀ w ∈ closure trialDisk, ‖c.aff i w‖ ≤ 2*c.ρ := fun w hw =>
    mem_closedBall_zero_iff.1 (mouth_closure _ (hi hw))
  have hD3 : ∀ w ∈ closure trialDisk, 0 < w.im → c.aff i w ∈ halfDisk (3*c.ρ) := by
    intro w hw him
    refine (mouth_mem _ _).2 ⟨?_, lt_of_le_of_lt (hbound w hw) (by linarith)⟩
    rw [haim]
    exact mul_pos hys him
  have hD3c : ∀ w ∈ closure trialDisk, c.aff i w ∈ closure (halfDisk (3*c.ρ)) := fun w hw =>
    closure_mono (mouth_disk_mono (by linarith)) (hi hw)
  have hcap : ∀ w : ℂ, c.cap i w = chartOf d c (c.aff i w) + d.z 0 := by
    intro w
    change c.F (c.aff i w) = c.F (c.aff i w) - d.z 0 + d.z 0
    rw [sub_add_cancel]
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ he
    have hsub : a.earlier y.1 ⊆ (fun z => z + d.z 0) '' y.2.trace y.1 := by
      refine closure_minimal ?_ (hm.1.2.1.image (continuous_add_const _)).isClosed
      rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
      refine ⟨y.2.η s, mem_insert_of_mem _ ⟨s, hs, rfl⟩, ?_⟩
      rw [hvpos s hs]
      change _ = Complex.exp (y.2.tipLog s) + 0 + d.z 0
      rw [add_zero, hm.1.2.2.2.2.2.1 s hs]
    obtain ⟨z, hz, e⟩ := hsub he
    have hg := hcut (hD3 w (subset_closure hw) ((mouth_mem w 3).1 hw).1)
    have e2 : chartOf d c (c.aff i w) = z := by
      rw [hcap] at e
      exact (add_right_cancel e).symm
    rw [e2] at hg
    exact (interior_subset hg).2 hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc : Continuous (c.aff i) := by
      change Continuous fun w : ℂ => (c.xs i : ℂ) + (c.ys i : ℂ) * w
      fun_prop
    refine hPL.1.comp (f := fun q : ℂ × ℂ => (c.aff i q.1, c.aff i q.2))
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousOn ?_
    rintro q ⟨h1, h2, h3⟩
    exact ⟨hD3c _ h1, hD3c _ h2, fun e => h3 (hainj e)⟩
  · intro z hz w hw hne
    obtain ⟨h1, h2⟩ := hPL.2 _ (hD3c z hz) _ (hD3c w hw) (fun e => hne (hainj e))
    refine ⟨?_, h2⟩
    have hdiff : c.aff i w - c.aff i z = (c.ys i : ℂ) * (w - z) := by
      rw [haff, haff]
      ring
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
    have hys' : (c.ys i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hys.ne'
    have e : (c.cap i w - c.cap i z) / (w - z)
        = (c.ys i : ℂ) * ((chartOf d c (c.aff i w) - chartOf d c (c.aff i z))
          / (c.aff i w - c.aff i z)) := by
      rw [hcap, hcap, hdiff, add_sub_add_right_eq_sub]
      field_simp
    rw [e]
    exact mouth_argOf hys h1
  · intro x hxa
    have hxa' := abs_lt.1 hxa
    have htd : ∀ x' : ℝ, x' ∈ Icc (-3 : ℝ) 3 →
        c.xs i + c.ys i * x' ∈ Ioo (-(3*c.ρ)) (3*c.ρ) := by
      intro x' hx'
      have h1 := hbound _ ((TrialDisk.2.2.2.2 x').2 hx')
      have e : c.aff i (x' : ℂ) = ((c.xs i + c.ys i * x' : ℝ) : ℂ) := by
        rw [haff]
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
      exact abs_lt.1 (lt_of_le_of_lt h1 (by linarith))
    have haffr : ∀ x' : ℝ, c.aff i (x' : ℂ) = ((c.xs i + c.ys i * x' : ℝ) : ℂ) := by
      intro x'
      rw [haff]
      push_cast
      ring
    set s : ℝ := c.xs i + c.ys i * x with hsdef
    have hsJ : s ∈ Ioo (-(3*c.ρ)) (3*c.ρ) := htd x ⟨by linarith [hxa'.1], by linarith [hxa'.2]⟩
    obtain ⟨hlt, hiso, f', hf', him⟩ := hx s hsJ
    let F : Flattening := ⟨(Homeomorph.addRight (-(d.z 0))).trans f'.F,
      fun z w => f'.L (z + -(d.z 0)) (w + -(d.z 0))⟩
    have hFF : ∀ z, F.F z = f'.F (z + -(d.z 0)) := fun _ => rfl
    have hsg : d.e.sign = 1 ∨ d.e.sign = -1 := by
      cases d.e <;> simp [Side.sign]
    refine ⟨t s, F, hlt, ?_, ?_, ?_, ?_, ?_⟩
    · have hI : a.I ∩ Iic y.1 = Iic y.1 := inter_eq_right.2 hvsub
      obtain ⟨⟨δ, hδ, _, hcont, hinj, hlf⟩, _, hfar⟩ := hiso
      rw [hI]
      have hδ' : 0 < min δ ((y.1 - t s)/2) := lt_min hδ (by linarith)
      have hsub : Icc (t s - min δ ((y.1 - t s)/2)) (t s + min δ ((y.1 - t s)/2))
          ⊆ Icc (t s - δ) (t s + δ) :=
        Icc_subset_Icc (by linarith [min_le_left δ ((y.1 - t s)/2)])
          (by linarith [min_le_left δ ((y.1 - t s)/2)])
      have hle : ∀ z ∈ Icc (t s - min δ ((y.1 - t s)/2)) (t s + min δ ((y.1 - t s)/2)),
          z ≤ y.1 := fun z hz => by
        have := min_le_right δ ((y.1 - t s)/2)
        linarith [hz.2]
      refine ⟨⟨_, hδ', fun z hz => hvsub (hle z hz), ?_, ?_, ?_, ?_⟩, hlt.le, ?_⟩
      · exact ((hcont.mono hsub).add (continuousOn_const (c := d.z 0))).congr
          fun z hz => hvpos z (hle z hz)
      · intro p1 hp q1 hq e
        rw [hvpos p1 (hle p1 hp), hvpos q1 (hle q1 hq)] at e
        exact hinj (hsub hp) (hsub hq) (add_right_cancel e)
      · have hmono : secantDomain (Icc (t s - min δ ((y.1 - t s)/2))
            (t s + min δ ((y.1 - t s)/2))) ⊆ secantDomain (Icc (t s - δ) (t s + δ)) :=
          fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
        refine (hlf.1.mono hmono).congr fun q hq => ?_
        exact hvarg q.1 q.2 hq.2.2 (hle _ hq.2.1)
      · intro q hq
        rw [hvarg q.1 q.2 hq.2.2 (hle _ hq.2.1), hvpos q.2 (hle _ hq.2.1),
          hvpos q.1 (hle _ hq.1), add_sub_add_right_eq_sub]
        exact hlf.2 q ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩
      · intro N hN hc
        have e : a.pos '' (Iic y.1 \ N)
            = Homeomorph.addRight (d.z 0) '' ((oldLine y.2 y.1).pos '' (Iic y.1 \ N)) := by
          rw [image_image]
          exact image_congr fun z hz => hvpos z hz.1
        rw [e, ← Homeomorph.image_closure, hvpos _ hlt.le] at hc
        obtain ⟨z, hz, e2⟩ := hc
        have e3 : z = (oldLine y.2 y.1).pos (t s) := add_right_cancel e2
        exact hfar N hN (e3 ▸ hz)
    · obtain ⟨hPf, h0, N, hN, hmono, himN⟩ := hf'
      have hpos : ∀ z ≤ y.1, F.F (a.pos z) = f'.F ((oldLine y.2 y.1).pos z) := by
        intro z hz
        rw [hFF, hvpos z hz, add_neg_cancel_right]
      refine ⟨⟨?_, ?_⟩, ?_, N ∩ Iio y.1, inter_mem hN (Iio_mem_nhds hlt), ?_, ?_⟩
      · refine hPf.1.comp (f := fun q : ℂ × ℂ => (q.1 + -(d.z 0), q.2 + -(d.z 0)))
          (by fun_prop) ?_
        rintro q ⟨_, _, h3⟩
        exact ⟨mem_univ _, mem_univ _, fun e => h3 (add_right_cancel e)⟩
      · intro z _ w _ hne
        obtain ⟨h1, h2⟩ := hPf.2 (z + -(d.z 0)) (mem_univ _) (w + -(d.z 0)) (mem_univ _)
          (fun e => hne (add_right_cancel e))
        rw [add_sub_add_right_eq_sub] at h1
        exact ⟨h1, h2⟩
      · rw [hpos _ hlt.le]
        exact h0
      · intro p1 hp q1 hq hpq
        change (F.F (a.pos p1)).re < (F.F (a.pos q1)).re
        rw [hpos p1 (le_of_lt hp.2), hpos q1 (le_of_lt hq.2)]
        exact hmono hp.1 hq.1 hpq
      · intro z hz
        rw [hpos z (le_of_lt hz.2)]
        exact himN z hz.1
    · rw [hcap, haffr, (htj s hsJ).2, hvpos _ hlt.le]
    · intro w hw hwim
      have e : c.cap i w + -(d.z 0) = chartOf d c (c.aff i w) := by
        rw [hcap, add_neg_cancel_right]
      rw [hFF, e, Complex.neg_im, him]
      have h1 := hside _ (hD3 w hw hwim)
      linarith
    · set x₀ : ℝ := x - d.e.sign/2 with hx₀
      have hx₀I : x₀ ∈ Icc (-3 : ℝ) 3 := by
        rcases hsg with h1 | h1 <;> rw [hx₀, h1] <;>
          exact ⟨by linarith [hxa'.1], by linarith [hxa'.2]⟩
      set s₀ : ℝ := c.xs i + c.ys i * x₀ with hs₀
      have hs₀J : s₀ ∈ Ioo (-(3*c.ρ)) (3*c.ρ) := htd x₀ hx₀I
      have hup : t s < t s₀ := by
        refine (hord s hsJ s₀ hs₀J).2 ?_
        have e : d.e.sign * (s - s₀) = c.ys i / 2 := by
          rcases hsg with h1 | h1 <;> rw [hsdef, hs₀, hx₀, h1] <;> ring
        rw [e]
        exact half_pos hys
      filter_upwards [Ioo_mem_nhdsGT hup] with w hw
      have hcvx : uIcc s s₀ ⊆ Ioo (-(3*c.ρ)) (3*c.ρ) := ordConnected_Ioo.uIcc_subset hsJ hs₀J
      have hwI : w ∈ uIcc (t s) (t s₀) := by
        rw [uIcc_of_le hup.le]
        exact ⟨hw.1.le, hw.2.le⟩
      obtain ⟨σ, hσ, hσw⟩ := intermediate_value_uIcc (htc.mono hcvx) hwI
      have hσJ := hcvx hσ
      set x₁ : ℝ := (σ - c.xs i) / c.ys i with hx₁
      have hσx : c.xs i + c.ys i * x₁ = σ := by
        rw [hx₁, mul_div_cancel₀ _ hys.ne']
        ring
      have hsign : 0 < d.e.sign * (x - x₁) := by
        have h1 := (hord s hsJ σ hσJ).1 (by rw [hσw]; exact hw.1)
        have e : d.e.sign * (s - σ) = c.ys i * (d.e.sign * (x - x₁)) := by
          rw [← hσx, hsdef]
          ring
        rw [e] at h1
        exact pos_of_mul_pos_right h1 hys.le
      have hx₁I : x₁ ∈ Icc (-3 : ℝ) 3 := by
        have hx3 : x ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hxa'.1], by linarith [hxa'.2]⟩
        have hbtw : x₁ ∈ uIcc x x₀ := by
          rcases le_total x x₀ with h1 | h1
          · have h2 : s ≤ s₀ := by
              rw [hsdef, hs₀]
              have := mul_le_mul_of_nonneg_left h1 hys.le
              linarith
            rw [uIcc_of_le h2, ← hσx, hsdef, hs₀] at hσ
            rw [uIcc_of_le h1]
            exact ⟨le_of_mul_le_mul_left (by linarith [hσ.1]) hys,
              le_of_mul_le_mul_left (by linarith [hσ.2]) hys⟩
          · have h2 : s₀ ≤ s := by
              rw [hsdef, hs₀]
              have := mul_le_mul_of_nonneg_left h1 hys.le
              linarith
            rw [uIcc_of_ge h2, ← hσx, hsdef, hs₀] at hσ
            rw [uIcc_of_ge h1]
            exact ⟨le_of_mul_le_mul_left (by linarith [hσ.1]) hys,
              le_of_mul_le_mul_left (by linarith [hσ.2]) hys⟩
        exact ordConnected_Icc.uIcc_subset hx3 hx₀I hbtw
      have hwle : w ≤ y.1 := by
        rw [← hσw]
        exact (hx σ hσJ).1.le
      refine ⟨x₁, (TrialDisk.2.2.2.2 x₁).2 hx₁I, hsign, ?_, ?_⟩
      · rw [hcap, haffr, hσx, (htj σ hσJ).2, hσw, hvpos w hwle]
      · rw [hvarg (t s) w hw.1 hwle]
        have h1 := harg s hsJ σ hσJ (by rw [hσw]; exact hw.1)
        rw [hσw] at h1
        rw [h1]
        change _ = _ + c.L (c.aff i (x : ℂ)) (c.aff i (x₁ : ℂ))
        rw [haffr x, haffr x₁, hσx]

theorem mouthFits (hm : ReadsFinal k (ctr d) y M)
    (h : Mouth d k r y (hvalue M) c t f)
    (hy : y.1 = r.1.1) (hv : ∀ᵐ x ∂p.R r, follows d k y x.2)
    {G : Fld d.b.U → Fld hWin} (hg : literalField d k c G) :
    d.fits k p r (recolour c G) := by
  have h' := h
  obtain ⟨hρ, _, hmap, _, hread, ht0, hx, _, hxs, hys, hcap⟩ := h'
  obtain ⟨hgc, hginj, hPL, hlift, hLt, _, htj, _⟩ := hread
  have h23 : halfDisk (2*c.ρ) ⊆ halfDisk (3*c.ρ) := mouth_disk_mono (by linarith)
  have h23c := closure_mono h23
  have hF : c.F = fun w => chartOf d c w + d.z 0 := by
    funext w
    simp [chartOf]
  have hFsub : ∀ z w : ℂ, c.F w - c.F z = chartOf d c w - chartOf d c z := by
    intro z w
    simp [chartOf]
  have hPF : PairLift (closure (halfDisk (2*c.ρ))) c.F c.L := by
    refine ⟨hPL.1.mono fun q hq => ⟨h23c hq.1, h23c hq.2.1, hq.2.2⟩, fun z hz w hw hne => ?_⟩
    rw [hFsub]
    exact hPL.2 z (h23c hz) w (h23c hw) hne
  have hFc : ContinuousOn c.F (closure (halfDisk (2*c.ρ))) := by
    rw [hF]
    exact (hgc.mono h23c).add continuousOn_const
  have hFi : InjOn c.F (closure (halfDisk (2*c.ρ))) := by
    intro x hx w hw he
    exact hginj (h23c hx) (h23c hw) (by simp [chartOf, he])
  have hFd : DifferentiableOn ℂ c.F (halfDisk (2*c.ρ)) := (mouth_chart h).1.mono h23
  have hFm : MapsTo c.F (closure (halfDisk (2*c.ρ))) (points d.b.U) := by
    intro w hw
    have h1 := hmap (h23c hw)
    rw [ctr, N30_1SelectedCut.mem_around_iff] at h1
    simpa [chartOf] using h1
  have han : anchored (halfDisk (2*c.ρ)) c.F c.a c.L := by
    refine ⟨⟨hPF.1.mono fun q hq => ⟨subset_closure hq.1, subset_closure hq.2.1, hq.2.2⟩,
      fun z hz w hw hne => hPF.2 z (subset_closure hz) w (subset_closure hw) hne⟩,
      ⟨hlift.1.mono h23, fun z hz => ?_⟩, fun z hz => hLt z (h23 hz)⟩
    have e : deriv c.F z = deriv (chartOf d c) z := by
      rw [hF, deriv_add_const]
    rw [e]
    exact hlift.2 z (h23 hz)
  have haim : ∀ (n : ℕ) (w : ℂ), c.aff n w = (c.xs n : ℂ) + (c.ys n : ℂ) * w := fun _ _ => rfl
  have hsmall : ∀ᶠ n in atTop, |c.xs n| + 3 * c.ys n < 2*c.ρ := by
    have h1 : Tendsto (fun n => |c.xs n| + 3 * c.ys n) atTop (𝓝 0) := by
      simpa using hxs.abs.add (hys.const_mul 3)
    exact h1.eventually_lt_const (by positivity)
  have hmaps : ∀ n, |c.xs n| + 3 * c.ys n < 2*c.ρ →
      MapsTo (c.aff n) (closure trialDisk) (closure (halfDisk (2*c.ρ))) := by
    intro n hn
    have hyn : 0 < c.ys n := c.pos n
    have h1 : MapsTo (c.aff n) trialDisk (halfDisk (2*c.ρ)) := by
      intro w hw
      have hw' := (mouth_mem w 3).1 hw
      refine (mouth_mem _ _).2 ⟨?_, ?_⟩
      · rw [haim]
        simpa using mul_pos hyn hw'.1
      · rw [haim]
        have h2 := norm_add_le (c.xs n : ℂ) ((c.ys n : ℂ) * w)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hyn] at h2
        have h3 := mul_le_mul_of_nonneg_left hw'.2.le hyn.le
        linarith
    refine h1.closure ?_
    change Continuous fun w : ℂ => (c.xs n : ℂ) + (c.ys n : ℂ) * w
    fun_prop
  refine ⟨hρ, hFc, hFi, hFd, hFm, han, hPF, hxs, hys, hg.1,
    Eventually.of_forall fun x => hg.2 x.1, ?_, ?_⟩
  · filter_upwards [hsmall, hcap] with n hn hc
    exact ⟨hmaps n hn, hc⟩
  · filter_upwards [hv] with x hxv
    intro a
    have h0J : (0 : ℝ) ∈ Ioo (-(3*c.ρ)) (3*c.ρ) := ⟨by linarith, by linarith⟩
    refine ⟨hy ▸ hxv.1, ?_, ?_⟩
    · have h1 := (htj 0 h0J).2
      have hlt := (hx 0 h0J).1
      rw [ht0] at h1 hlt
      rw [Complex.ofReal_zero] at h1
      change c.F 0 = a.pos r.2.2.1
      rw [hxv.2.2.1 _ hlt.le, ← h1]
      simp [chartOf]
    · filter_upwards [hsmall] with n hn
      have h1 := trialReady hm h hxv n (hmaps n hn)
      rw [← hy]
      exact h1

end Items
end IGBlueprint.Lib.N27_1.Q025
