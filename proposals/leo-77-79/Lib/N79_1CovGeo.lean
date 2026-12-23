import IGBlueprint.Lib.N79_1CovScl
import IGBlueprint.Lib.N79_1CovSlt
import IGBlueprint.Lib.N6_3FinReach

/-!
# The corner at the exit of a pocket: the second curve follows a path in a slit coordinate

`FolK` is `N5_2Fin.Follows` for any symmetric coordinate `K` of the unit disc in place of the Koebe map; `folK_of_segments` and `reach_K` are
`N5_2Fin.follows_of_segments` and `N6_3Fin.reach_point` for it, with the same proofs.

`exit_det`: when the followed path leaves through the flank and stays off a ball about the entry until then, the second curve reaches the open
arc of the pocket and stays in the image of the outside of the ball until then.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N62_6Fin.Qk (Bnd esc_in)

local notation "I" => unitInterval

variable {p : Pocket} {c : Curve}

/-- The curve `d` follows the image of `e`, as long as `e` is in the image of the ball of radius `r` under `K`. -/
def FolK (p : Pocket) (x₀ y₀ : ℝ) (K : ℂ → ℂ) (e d : Curve) (r : ℝ) : Prop :=
  ∀ T ∈ I, (∀ t ∈ Icc 0 T, ∃ z ∈ closedBall (0 : ℂ) r, e.run t = pt (K z)) →
    ∃ s ∈ I, translate y₀ (d.run s) = p.chart (translate x₀ (e.run T)) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 T, translate y₀ (d.run u) = p.chart (translate x₀ (e.run u'))

/-- **Equal segments of the two launches give the following relation.** -/
theorem folK_of_segments (hp : p.ofChord c) {x₀ y₀ : ℝ} {F K : ℂ → ℂ} (hK : Sym 1 K)
    (hKo : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → K z + (x₀ : ℂ) ∈ openSide p.side)
    (hF : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → localCoord p.chart (K z + (x₀ : ℂ)) = F z + (y₀ : ℂ))
    {R r r₁ r₂ r₃ : ℝ} {Q T : ℂ → ℂ} (hQ : Sym R Q) (hT : Sym R T) (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (h₃ : r₂ < r₃) (hR : r₃ < R)
    (hTF : ∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Q z)
    (hon : ∀ w ∈ closedBall (0 : ℂ) r, ∃ z ∈ ball (0 : ℂ) r₁, T z = w)
    {w v : Word} (hw : w.ready) (hv : v.ready) {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a)
    (hb : Lift (ball 0 R) (fun z => K (T z)) b) {e d : Curve}
    (he0 : e.run 0 = pt 0) (he : e.trace ⊆ closure half) (hd0 : d.run 0 = pt 0) (hd : d.trace ⊆ closure half)
    (h : (lau w Q a).segment (nst r₁ r₂ r₃) d = (lau v (fun z => K (T z)) b).segment (nst r₁ r₂ r₃) e) :
    FolK p x₀ y₀ K e d r := by
  have hE : Sym R (fun z => K (T z)) := hK.comp hT fun z hz => (hTF z hz).1
  -- the common coordinate
  have key : ∀ z ∈ cdisk r₁, translate y₀ (pt (Q z)) = p.chart (translate x₀ (pt (K (T z)))) := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := cdisk_sub_ball ((h₂.trans h₃).trans hR) hz
    have h1 := (hTF z hzR).1
    have h2 := hT.nonneg hzR hz.1
    have h3 := pocket_finite hp (hKo _ h1 h2)
    show pt (Q z + (y₀ : ℂ)) = p.chart (pt (K (T z) + (x₀ : ℂ)))
    rw [h3, hF _ h1 h2, (hTF z hzR).2]
  intro S hS hin
  obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, hr⟩ := segment_step hQ hE h₁ h₂ h₃ hR hw hv ha hb he0 he hd0 hd h
    hS fun t ht => by
      obtain ⟨y, hy, hyt⟩ := hin t ht
      obtain ⟨x, hx, rfl⟩ := hon y hy
      exact ⟨x, hx, hyt⟩
  refine ⟨s, hs, ?_, fun u hu => ?_⟩
  · rw [hz1, hz2]
    exact key z hz
  · obtain ⟨u', hu', y, hy, hy1, hy2⟩ := hr u hu
    refine ⟨u', hu', ?_⟩
    rw [hy1, hy2]
    exact key y hy

/-- **The second curve reaches the image of the end of the followed part**, and before it only visits images of earlier points. -/
theorem reach_K (hp : p.ofChord c) {x₀ y₀ : ℝ} {K : ℂ → ℂ} (hK : Sym 1 K) {rad : ℕ → ℝ} (hmono : Monotone rad)
    (hrad : ∀ x < 1, ∃ m, x < rad m) {e d : Curve}
    (he : e.trace ⊆ closure half) {τ : ℝ} (hτ0 : 0 < τ) (hτI : τ ∈ I)
    (hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (K z))
    (hfol : ∀ m, FolK p x₀ y₀ K e d (rad m)) :
    ∃ s ∈ I, translate y₀ (d.run s) = p.chart (translate (x₀ : ℝ) (e.run τ)) ∧
      ∀ u ∈ Ico 0 s, ∃ u' ∈ Ico 0 τ,
        translate y₀ (d.run u) = p.chart (translate (x₀ : ℝ) (e.run u')) := by
  -- by compactness, up to a time before the escape it is in the image of a smaller disc
  have hcpt : ∀ S ∈ Ico 0 τ, ∃ m, ∀ t ∈ Icc 0 S,
      ∃ z ∈ closedBall (0 : ℂ) (rad m), e.run t = pt (K z) := by
    intro S hS
    set O : ℕ → Set Sph := fun m => pt '' (K '' (ball 0 1 ∩ ball 0 (rad m)))
    have hO : ∀ m, IsOpen (O m) := by
      intro m
      refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
      exact SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter isOpen_ball)
        (hK.diff.mono inter_subset_left) (hK.inj.mono inter_subset_left)
    have hK : IsCompact (e.run '' Icc 0 S) :=
      isCompact_Icc.image_of_continuousOn ((continuousOn_run e).mono fun t ht =>
        ⟨ht.1, ht.2.trans (hS.2.le.trans hτI.2)⟩)
    have hcov : e.run '' Icc 0 S ⊆ ⋃ m, O m := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, hz, -, hzt⟩ := hin t ⟨ht.1, lt_of_le_of_lt ht.2 hS.2⟩
      obtain ⟨m, hm⟩ := hrad _ (mem_ball_zero_iff.1 hz)
      exact mem_iUnion.2 ⟨m, K z, ⟨z, ⟨hz, mem_ball_zero_iff.2 hm⟩, rfl⟩, hzt.symm⟩
    have hdir : Directed (· ⊆ ·) O := by
      refine directed_of_isDirected_le fun i j hij => ?_
      exact image_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball (hmono hij))))
    obtain ⟨m, hm⟩ := hK.elim_directed_cover O hO hcov hdir
    refine ⟨m, fun t ht => ?_⟩
    obtain ⟨_, ⟨z, ⟨-, hz⟩, rfl⟩, h⟩ := hm (mem_image_of_mem _ ht)
    exact ⟨z, ball_subset_closedBall hz, h.symm⟩
  set Ψ : ℝ → Sph := fun t => p.chart (translate (x₀ : ℝ) (e.run t)) with hΨ
  have hΨc : ContinuousOn Ψ I := by
    obtain ⟨hcont, -, -, -, -⟩ := N5_2L.pocket_chart hp
    refine hcont.comp (((N5_2.continuous_translate _).continuousOn).comp (continuousOn_run e)
      (mapsTo_univ _ _)) fun t ht => ?_
    exact N5_2L.translate_closure (Complex.ofReal_im _) (he ⟨t, ht, rfl⟩)
  -- times tending to the escape
  obtain ⟨S, hSmono, hSlt, hSlim⟩ := exists_seq_strictMono_tendsto' hτ0
  have hSI : ∀ n, S n ∈ Ico 0 τ := fun n => ⟨(hSlt n).1.le, (hSlt n).2⟩
  have hSI' : ∀ n, S n ∈ I := fun n => ⟨(hSI n).1, (hSI n).2.le.trans hτI.2⟩
  have hstep : ∀ n, ∃ s ∈ I, translate y₀ (d.run s) = Ψ (S n) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 (S n), translate y₀ (d.run u) = Ψ u' := by
    intro n
    obtain ⟨m, hm⟩ := hcpt (S n) (hSI n)
    exact hfol m (S n) (hSI' n) hm
  choose s hs hsΨ hsb using hstep
  obtain ⟨s', hs', φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq hs
  have hDc : ContinuousOn (fun t => translate y₀ (d.run t)) I :=
    ((N5_2.continuous_translate _).continuousOn).comp (continuousOn_run d) (mapsTo_univ _ _)
  have h1 : Tendsto (fun n => translate y₀ (d.run (s (φ n)))) atTop (𝓝 (translate y₀ (d.run s'))) :=
    (hDc s' hs').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hs _⟩)
  have h2 : Tendsto (fun n => Ψ (S (φ n))) atTop (𝓝 (Ψ τ)) :=
    (hΨc τ hτI).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hSlim.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hSI' _⟩)
  have h3 : translate y₀ (d.run s') = Ψ τ := by
    refine tendsto_nhds_unique h1 (h2.congr fun n => (hsΨ _).symm)
  refine ⟨s', hs', h3, fun u hu => ?_⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨u', hu', hue⟩ := hsb (φ n) u ⟨hu.1, le_of_lt hn⟩
  exact ⟨u', ⟨hu'.1, lt_of_le_of_lt hu'.2 (hSI _).2⟩, hue⟩


/-- **The second curve reaches the arc of the pocket near the exit.** -/
theorem exit_det (hp : p.ofChord c) {ρ y₀ R : ℝ} (hρ : 0 < ρ) {G : ℂ → ℂ} (hK : Sym 1 fun z => koe p.side.sign ρ (G z))
    (hsur : ∀ z' ∈ ball (0:ℂ) 1, 0 ≤ z'.im → R < ‖koe p.side.sign ρ z' + ((p.side.sign * ρ : ℝ) : ℂ)‖ → ∃ z ∈ ball (0:ℂ) 1, 0 ≤ z.im ∧ G z = z')
    {rad : ℕ → ℝ} (hmono : Monotone rad) (hrad : ∀ x < 1, ∃ m, x < rad m) {e d : Curve} (he0 : e.run 0 = pt 0) (he : e.trace ⊆ closure half)
    (hex : Exi p.side ρ (R + 1) e) (hfol : ∀ m, FolK p (p.side.sign * ρ) y₀ (fun z => koe p.side.sign ρ (G z)) e d (rad m)) :
    ∃ s ∈ I, translate y₀ (d.run s) ∈ bank p.chart p.side.opp ∧
      ∀ u ∈ Icc 0 s, ∃ ζ : ℂ, pt ζ ∈ closure half ∧ R < ‖ζ‖ ∧ translate y₀ (d.run u) = p.chart (pt ζ) := by
  obtain ⟨⟨t', ⟨x, hx, hxe⟩, hbef⟩, ⟨t₁, h1, h2⟩⟩ := hex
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
  -- a point of the path off the ball
  have hoff : ∀ t ∈ Icc (0:ℝ) t', ∀ w : ℂ, e.run t = pt w → R < ‖w + ((p.side.sign * ρ : ℝ) : ℂ)‖ := by
    intro t ht w hw
    have htI : t ∈ I := ⟨ht.1, ht.2.trans t'.2.2⟩
    have h3 : e.rep ⟨t, htI⟩ ∈ far p.side ρ (R + 1) := h2 ⟨t, htI⟩ (le_trans (show (⟨t, htI⟩ : I) ≤ t' from ht.2) hle)
    rw [← hrun ⟨t, htI⟩, show e.run ((⟨t, htI⟩ : I) : ℝ) = pt w from hw] at h3
    by_contra h4
    refine h3 ⟨w, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add]; linarith [not_lt.1 h4]
  have hin := esc_in (p := p) hσ hρ he hbef
  obtain ⟨s, hs, hse, hsb⟩ := reach_K (x₀ := p.side.sign * ρ) (y₀ := y₀) hp hK hmono hrad he hτ0 t'.2 (fun t ht => by
    obtain ⟨z', hz', hi, hz⟩ := hin t ht
    obtain ⟨z, hzb, hzi, rfl⟩ := hsur z' hz' hi (hoff t ⟨ht.1, ht.2.le⟩ _ hz)
    exact ⟨z, hzb, hzi, hz⟩) hfol
  have hpos : 0 < p.side.opp.sign * (x + p.side.sign * ρ) := by
    rw [N5_2Fin.opp_sign] at hx ⊢
    nlinarith [hσ]
  have htr : ∀ w : ℂ, translate ((p.side.sign * ρ : ℝ) : ℂ) (pt w) = pt (w + ((p.side.sign * ρ : ℝ) : ℂ)) := fun _ => rfl
  have hend : translate ((p.side.sign * ρ : ℝ) : ℂ) (e.run t') = realPt (x + p.side.sign * ρ) := by
    rw [hxe']; show pt _ = pt _; congr 1; push_cast; ring
  have himg : ∀ u' ∈ Icc (0:ℝ) t', ∃ ζ : ℂ, pt ζ ∈ closure half ∧ R < ‖ζ‖ ∧
      p.chart (translate ((p.side.sign * ρ : ℝ) : ℂ) (e.run u')) = p.chart (pt ζ) := by
    intro u' hu'
    have hu'I : u' ∈ I := ⟨hu'.1, hu'.2.trans t'.2.2⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, e.run u' = pt w := by
      rcases hu'.2.lt_or_eq with h | h
      · obtain ⟨z, -, -, hz⟩ := hin u' ⟨hu'.1, h⟩; exact ⟨_, hz⟩
      · exact ⟨x, by rw [h, hxe']; rfl⟩
    refine ⟨w + ((p.side.sign * ρ : ℝ) : ℂ), ?_, hoff u' hu' w hw, by rw [hw, htr]⟩
    have h4 := N5_2L.translate_closure (Complex.ofReal_im (p.side.sign * ρ)) (he ⟨u', hu'I, rfl⟩)
    rw [hw] at h4; exact h4
  refine ⟨s, hs, ?_, fun u hu => ?_⟩
  · rw [hse, hend]; exact ⟨_, ⟨_, hpos, rfl⟩, rfl⟩
  · rcases hu.2.lt_or_eq with h | h
    · obtain ⟨u', hu', hue⟩ := hsb u ⟨hu.1, h⟩
      rw [hue]; exact himg u' ⟨hu'.1, hu'.2.le⟩
    · rw [h, hse]; exact himg t' ⟨hτ0.le, le_rfl⟩

end IGBlueprint.Lib.N79_1Cov
