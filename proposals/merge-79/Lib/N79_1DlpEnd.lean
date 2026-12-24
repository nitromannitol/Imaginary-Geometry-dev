import IGBlueprint.Lib.N79_1DlpCor
import IGBlueprint.Lib.N79_1DlpStr
import IGBlueprint.Lib.N79_1DlpWrd
import IGBlueprint.Lib.N79_1DlsClk
import IGBlueprint.Lib.N79_1HitContactRoot
import IGBlueprint.Lib.N79_1SndGraphBack
import IGBlueprint.Lib.N79_1SndRayCarried

/-!
# Node 79.1, change of coordinates in a pocket: from the edge lines to the sample

`finish`: both arcs at once. The first edge line passes `i tp` along the grown piece, the second one goes on from there as line 2; a rational point just
beyond the contact has a pocket which begins at the contact, and `core` applies to it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail IGBlueprint.Root79Line2 IGBlueprint.Root79Transport
open IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N62_4
open IGBlueprint.Lib.N79_1RingEdge

variable {p : PairParameters} {I J : AnnularCut} {A B C c₁ y : Curve} {T t tp : ℝ} {Φ Φc : ℂ → ℂ} {n₀ : ℤ}

theorem window_sub (p₀ : PairParameters) (g : Grown I J A T Φ) : J.window ≤ I.window := by
  intro x hx
  change x ∈ points _ at hx ⊢
  have hxJ : pt x ∈ J.region := by
    have : x ∈ pt ⁻¹' J.region := interior_subset hx
    exact this
  have hext : Extended J.map (pt '' AnnularCut.ring J.modulus) J.region := g.markJ.2.2.2.2.1
  obtain ⟨y, ⟨ζ, hζ, rfl⟩, hye⟩ := hext.1.2.2.1.surjOn hxJ
  have hζ0 : ζ ≠ 0 := by
    intro h0
    have := hζ.1
    rw [h0, norm_zero] at this
    exact absurd this (not_lt.2 (Real.exp_pos _).le)
  set w : ℂ := Complex.log ζ + (J.modulus : ℂ) with hw
  have hwS : w ∈ J.openStrip := by
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have e : w.re = Real.log ‖ζ‖ + J.modulus := by simp [hw, Complex.log_re]
    have h4 := (Real.lt_log_iff_exp_lt hn).2 hζ.1
    have h5 := Real.log_neg hn hζ.2
    change w.re ∈ Ioo 0 J.modulus
    rw [e]
    exact ⟨by linarith, by linarith⟩
  have hwe : J.logPoint w = pt x := by
    unfold AnnularCut.logPoint
    rw [hw, add_sub_cancel_right, Complex.exp_log hζ0]
    exact hye
  have h4 : value (I.logPoint (Φ w)) ∈ points I.window := (rayFacts_marked p₀ I g.markI).maps (g.reads.2.1 w hwS).1
  rw [(g.reads.2.1 w hwS).2, hwe] at h4
  exact h4

/-- The grown line is finite and continuous. -/
theorem line_val (hI : I.marked) (hA : A.trace ⊆ I.strip ∪ I.base) :
    (∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (value (A.run u))) ∧ ContinuousOn (fun u => value (A.run u)) (Icc 0 1) := by
  have h := fun u (hu : u ∈ Icc (0:ℝ) 1) => (N79_1Dls.strip_run hI hA hu).1
  exact ⟨h, N79_1Dls.cont_value h⟩

/-- A point of the pocket's side near the contact is not on the chord. -/
theorem free_near {σ : Side} (hc : Good c₁) {x m ε z₀ q₀ s₁ : ℝ} {κ : ℝ → ℝ} (K : LClk c₁ (edgeOf c₁ x m ε) x κ) (hs : s₁ ∈ Ioo (0:ℝ) 1)
    (e : c₁.run (κ s₁) = realPt z₀) (hz : z₀ = x - tp) (hq : 0 < σ.sign * (tp - q₀))
    (free : ∀ u : ℝ, 0 < σ.sign * (tp - u) → σ.sign * (tp - u) ≤ σ.sign * (tp - q₀) → pt ((u:ℂ) * Complex.I) ∉ (edgeOf c₁ x m ε).trace) :
    ∃ r > (0:ℝ), ∀ u : ℝ, σ.sign * z₀ < σ.sign * u → σ.sign * u ≤ σ.sign * z₀ + r → realPt u ∉ c₁.trace := by
  have h0 : κ 0 < κ s₁ := K.mono ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
  have h1 : κ s₁ < κ 1 := K.mono ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2
  have sI := K.maps ⟨hs.1.le, hs.2.le⟩
  obtain ⟨r, hr, close⟩ := time_close hc.1 sI e (lt_min (sub_pos.2 h0) (sub_pos.2 h1))
  refine ⟨min (r/2) (σ.sign * (tp - q₀)), lt_min (by linarith) hq, fun u h2 h3 => ?_⟩
  rintro ⟨v, hv, ev⟩
  have hd : σ.sign * u - σ.sign * z₀ ≤ r/2 := by linarith [min_le_left (r/2) (σ.sign * (tp - q₀))]
  have hd' : σ.sign * u - σ.sign * z₀ ≤ σ.sign * (tp - q₀) := by linarith [min_le_right (r/2) (σ.sign * (tp - q₀))]
  have hn : ‖((u:ℝ):ℂ) - (z₀:ℝ)‖ < r := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_side (σ := σ) (by rw [mul_sub]; linarith), mul_sub]; linarith
  have h4 := abs_lt.1 (close v hv (u:ℂ) ev hn)
  have h5 : v ∈ Icc (κ 0) (κ 1) := ⟨by linarith [min_le_left (κ s₁ - κ 0) (κ 1 - κ s₁)], by linarith [min_le_right (κ s₁ - κ 0) (κ 1 - κ s₁)]⟩
  obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc zero_le_one K.cont h5
  refine free (x - u) ?_ ?_ ⟨w, hw, ?_⟩
  · rw [show tp - (x - u) = u - z₀ by rw [hz]; ring, mul_sub]; linarith
  · rw [show tp - (x - u) = u - z₀ by rw [hz]; ring, mul_sub]; exact hd'
  · rw [K.run w hw, ev]
    exact congrArg pt (toS_real x u)

/-- **Both arcs.** -/
theorem finish {σ : Side} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (h : Fld I.window) {U : Set (Word × (Curve × HField))} {c ε : ℚ}
    (ok : EdgeOk p J true (c,ε,J.force)) {c' ε' x : ℚ} (hε' : 2 * (ε':ℝ) < min π I.modulus) (hx : |(x:ℝ) - c'| < ε') (htp : |tp - c'| < ε')
    (hΦ : Φc ((J.force:ℂ) * Complex.I) = (tp:ℂ) * Complex.I) {gf : HField} (hg : restrictField (halfDisc c' ε') gf = I.edgeField p h c' ε')
    (g₁ : Good c₁) (g₂ : Good y) (gp : Pasted c₁ y σ) (side : 0 < σ.sign * (x - tp)) (H : Hit A T t tp n₀)
    (one : ∃ s1 ∈ Icc (0:ℝ) 1, (edgeOf c₁ x c' ε').run s1 = pt ((tp:ℂ)*Complex.I) ∧
      ∀ t ∈ Icc (0:ℝ) 1, (edgeOf c₁ x c' ε').run t = pt ((tp:ℂ)*Complex.I) → t = s1)
    (free : ∃ q₀ : ℝ, 0 < σ.sign * (tp - q₀) ∧ ∀ u : ℝ, 0 < σ.sign * (tp - u) → σ.sign * (tp - u) ≤ σ.sign * (tp - q₀) →
      pt ((u:ℂ) * Complex.I) ∉ (edgeOf c₁ x c' ε').trace)
    (along : ∃ (a b : ℝ) (θ : ℝ → ℝ), a < t ∧ t < b ∧ ContinuousOn θ (Icc a b) ∧ StrictMonoOn θ (Icc a b) ∧ MapsTo θ (Icc a b) (Icc 0 1) ∧
      ∀ u ∈ Icc a b, (edgeOf c₁ x c' ε').run (θ u) = pt (value (A.run u) + n₀ * τ))
    (two : ∃ s2 ∈ Ico (0:ℝ) 1, (edgeOf y x c' ε').run s2 = pt ((tp:ℂ)*Complex.I) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (edgeOf y x c' ε').run t = pt ((tp:ℂ)*Complex.I) → t = s2) ∧
      ∀ T₀ ∈ Ico (0:ℝ) 1, B.part T₀ 1 = C.map (fun q => pt (Φc (value q))) → ∀ δ > (0:ℝ),
        ∃ δ1 ∈ Ioc (0:ℝ) δ, ∃ δ2 ∈ Ioc (0:ℝ) δ, B.run '' Icc T₀ (T₀+δ1) = (edgeOf y x c' ε').run '' Icc s2 (s2+δ2))
    (hB : B.Simple) (tail : IsStoppedTail I J Φc B C) {w : Word} {b : ℝ}
    (pock : ∀ q : ℚ, 0 < σ.sign * (q:ℝ) → ∃ P : Pocket, P.ofChord c₁ ∧ P.side = σ ∧ pt (q:ℂ) ∈ P.base ∧
      ∃ v, P.readsWord w v b ∧ ∃ a, Usual U a v (P.inPocket p.q (xfield p x gf)) ∧ P.branch y = a.path)
    (opn : ∀ (P : Pocket) (v : Word), Ent c₁ P (x - tp) → P.side = σ → P.readsWord w v b → openingWord v = openingWord (eword p J c ε)) :
    LineSample p U J (restrictField J.window h) C c ε := by
  have hx' : |-(x:ℝ) + c'| < ε' := by rwa [show -(x:ℝ) + c' = -(x - c') by ring, abs_neg]
  obtain ⟨κ, K⟩ := line_clock g₁ hx' one
  obtain ⟨a₀, b₀, θ, hat, htb, θc, θm, θI, θr⟩ := along
  have vc := (line_val g.markI g.line.2.2.2).2
  have tab : t ∈ Icc a₀ b₀ := ⟨hat.le, htb.le⟩
  have θt : θ t ∈ Ioo (0:ℝ) 1 := by
    have h1 := θm ⟨le_rfl, (hat.trans htb).le⟩ tab hat
    have h2 := θm tab ⟨(hat.trans htb).le, le_rfl⟩ htb
    exact ⟨(θI ⟨le_rfl, (hat.trans htb).le⟩).1.trans_lt h1, h2.trans_le (θI ⟨(hat.trans htb).le, le_rfl⟩).2⟩
  obtain ⟨e₁, zin, zarc⟩ := germ_of vc g.time H K hat htb θc θm θI θr
  obtain ⟨q₀, hq₀, free⟩ := free
  obtain ⟨r, hr, fr⟩ := free_near g₁ K θt e₁ rfl hq₀ free
  -- a rational point beyond the contact
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, σ.sign * (x - tp) < σ.sign * (q:ℝ) ∧ σ.sign * (q:ℝ) ≤ σ.sign * (x - tp) + r := by
    cases σ
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (x:ℝ) - tp - r < x - tp by linarith)
      exact ⟨q, by simp only [Side.sign]; linarith, by simp only [Side.sign]; linarith⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (x:ℝ) - tp < x - tp + r by linarith)
      exact ⟨q, by simp only [Side.sign]; linarith, by simp only [Side.sign]; linarith⟩
  obtain ⟨P, hP, hs, hb, v, hv, a, us, br⟩ := pock q (side.trans hq1)
  have hb' : realPt q ∈ P.base := by
    have e : realPt (q:ℝ) = pt (q:ℂ) := by unfold realPt; push_cast; rfl
    rw [e]; exact hb
  have first : P.first = κ (θ t) := entry_at g₁ hP hs side (K.maps ⟨θt.1.le, θt.2.le⟩) e₁ hq1 (fun u h1 h2 => fr u h1 (h2.trans hq2)) hb'
  have E : Ent c₁ P (x - tp) := ⟨g₁, hP, by rw [first]; exact e₁⟩
  -- line 2
  obtain ⟨s₂, hs₂, e₂, u₂, germ⟩ := two
  obtain ⟨κ₂, K₂⟩ := line_clock g₂ hx' ⟨s₂, ⟨hs₂.1, hs₂.2.le⟩, e₂, u₂⟩
  obtain ⟨T', hT', k, kc, km, kI, k0, -, hk⟩ := N79_1Dls.tail_clock g.markJ hB hc.cont (fun z a b h1 h2 h3 h4 => IGBlueprint.Root79Back.not_const g hc h1 h2 h3 h4) tail
  have par : B.part T' 1 = C.map (fun q => pt (Φc (value q))) := by
    obtain ⟨⟨T'', hT'', e⟩, -, Cs, -, Ct⟩ := id tail
    have e3 : B.run T'' = pt (Φc ((J.force:ℂ)*Complex.I)) := by
      rw [← IGBlueprint.Lib.N1_1J.part_start B T'' 1, e]; exact tail_start I J g.markJ.2.2.2.1 hc C Ct Cs
    have e4 : B.run T' = pt (Φc ((J.force:ℂ)*Complex.I)) := by
      rw [hk T' ⟨le_rfl, hT'.2.le⟩, k0]
      have : C.run 0 = pt ((J.force:ℂ)*Complex.I) := Cs
      rw [this]; rfl
    rw [hB ⟨hT'.1, hT'.2.le⟩ ⟨hT''.1, hT''.2.le⟩ (e4.trans e3.symm)]; exact e
  have L : Loc A c₁ y B P T T' x tp := by
    refine ⟨E, hs ▸ gp, zin, by rw [first]; exact zarc, κ₂ s₂, K₂.maps ⟨hs₂.1, hs₂.2.le⟩, K₂.at_real ⟨hs₂.1, hs₂.2.le⟩ e₂, fun δ hδ => ?_⟩
    obtain ⟨δ1, h1, δ2, h2, him⟩ := germ T' hT' par (min (δ/2) (1 - T')) (lt_min (by linarith) (by linarith [hT'.2]))
    obtain ⟨r', hr', aft⟩ := K₂.after hs₂ h2.1
    refine ⟨r', hr', fun s hs _ z ez => ?_⟩
    obtain ⟨u, hu, uI, eu⟩ := aft s hs
    have h3 : (edgeOf y x c' ε').run u ∈ B.run '' Icc T' (T'+δ1) := by rw [him]; exact ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
    obtain ⟨b', hb', e'⟩ := h3
    have h4 := h1.2.trans (min_le_left _ _)
    have h5 := h1.2.trans (min_le_right _ _)
    refine ⟨b', ⟨hb'.1, by linarith [hb'.2]⟩, by linarith [hb'.2], ?_⟩
    rw [e', K₂.run u uI, eu, ez]; rfl
  exact core g hc (window_sub p g) h ok rfl hε' htp hΦ hg L us br (opn P v E hs hv) hB hT' kc km kI k0 tail.2.2.1 tail.2.2.2.2 hk

end IGBlueprint.Lib.N79_1Dlp
