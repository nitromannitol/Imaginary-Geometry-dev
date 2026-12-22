import IGBlueprint.Lib.N5_2FinJ
import IGBlueprint.Lib.N5_2FinN

/-!
# Node 5.2, final assembly, part O: the second curve reaches the holder arc

The curve `e` of the pocket, read from the base point `x₀ = side.sign * ρ`, escapes beyond the
flank; the second curve `d` follows the image of `e` in every coordinate of the family.

* `Follows`: the exact relation of the two curves up to a time;
* `follows_of_segments`: it comes from equal segments of two launches;
* `reach_bank`: the second curve first meets the holder in its open arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest

open scoped unitInterval

variable {p : Pocket} {c : Curve}

/-- As long as `e` is in the image of the closed disc of radius `r`, the curve `d` follows its image
under the chart. -/
def Follows (p : Pocket) (ρ y₀ : ℝ) (e d : Curve) (r : ℝ) : Prop :=
  ∀ T ∈ I, (∀ t ∈ Icc 0 T, ∃ z ∈ closedBall (0 : ℂ) r, e.run t = pt (koe p.side.sign ρ z)) →
    ∃ s ∈ I, translate y₀ (d.run s) = p.chart (translate (p.side.sign * ρ : ℝ) (e.run T)) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 T,
        translate y₀ (d.run u) = p.chart (translate (p.side.sign * ρ : ℝ) (e.run u'))

/-- **Equal segments of the two launches give the following relation.** -/
theorem follows_of_segments (hp : p.ofChord c) {ρ y₀ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im →
      localCoord p.chart (koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ)) = F z + (y₀ : ℂ))
    {R r r₁ r₂ r₃ : ℝ} {Q T : ℂ → ℂ} (hQ : Sym R Q) (hT : Sym R T) (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (h₃ : r₂ < r₃) (hR : r₃ < R)
    (hTF : ∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Q z)
    (hon : ∀ w ∈ closedBall (0 : ℂ) r, ∃ z ∈ ball (0 : ℂ) r₁, T z = w)
    {w v : Word} (hw : w.ready) (hv : v.ready) {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a)
    (hb : Lift (ball 0 R) (fun z => koe p.side.sign ρ (T z)) b) {e d : Curve}
    (he0 : e.run 0 = pt 0) (he : e.trace ⊆ closure half) (hd0 : d.run 0 = pt 0)
    (hd : d.trace ⊆ closure half)
    (h : (lau w Q a).segment (nst r₁ r₂ r₃) d =
      (lau v (fun z => koe p.side.sign ρ (T z)) b).segment (nst r₁ r₂ r₃) e) :
    Follows p ρ y₀ e d r := by
  have hE : Sym R (fun z => koe p.side.sign ρ (T z)) :=
    (sym_koe (sign_sq p.side) hρ).comp hT fun z hz => (hTF z hz).1
  -- the common coordinate
  have key : ∀ z ∈ cdisk r₁, translate y₀ (pt (Q z)) =
      p.chart (translate (p.side.sign * ρ : ℝ) (pt (koe p.side.sign ρ (T z)))) := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := cdisk_sub_ball ((h₂.trans h₃).trans hR) hz
    have h1 := (hTF z hzR).1
    have h2 := hT.nonneg hzR hz.1
    have h3 := pocket_finite hp (koe_mem (s := p.side) hρ h1 h2)
    show pt (Q z + (y₀ : ℂ)) = p.chart (pt (koe p.side.sign ρ (T z) + ((p.side.sign * ρ : ℝ) : ℂ)))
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

/-- **The second curve first meets the holder in its open arc.** -/
theorem reach_bank (hp : p.ofChord c) {ρ y₀ : ℝ} (hρ : 0 < ρ) {rad : ℕ → ℝ} (hmono : Monotone rad)
    (hrad : ∀ x < 1, ∃ m, x < rad m) {e d : Curve} (he0 : e.run 0 = pt 0)
    (he : e.trace ⊆ closure half) (hesc : Esc p.side.opp ρ e)
    (hfol : ∀ m, Follows p ρ y₀ e d (rad m)) :
    ∃ s ∈ I, translate y₀ (d.run s) ∈ bank p.chart p.side.opp ∧
      ∀ u ∈ Ico 0 s, translate y₀ (d.run u) ∉ c.trace := by
  obtain ⟨t', ⟨x, hx, hxe⟩, hbef⟩ := hesc
  set τ : ℝ := (t' : ℝ) with hτ
  have hτI : τ ∈ I := t'.2
  have hσ := sign_sq' p.side
  have hrun : ∀ t : I, e.run t = e.rep t := N17_2Chart.run_coe e
  have hxe' : e.run τ = realPt x := by rw [hτ, hrun, hxe]
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun h => ?_
    rw [← h, he0] at hxe'
    have h1 : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective hxe'
    have h2 : x = 0 := by exact_mod_cast h1.symm
    rw [h2, mul_zero] at hx
    linarith
  -- before the escape, `e` is in the image of the open disc
  have hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe p.side.sign ρ z) := by
    intro t ht
    have htI : t ∈ I := ⟨ht.1, ht.2.le.trans hτI.2⟩
    have h1 : e.run t ∉ flk p.side.opp ρ := by
      rw [hrun ⟨t, htI⟩]
      exact hbef ⟨t, htI⟩ ht.2
    rcases closure_half_cases (he ⟨t, htI, rfl⟩) with h | ⟨ζ, hζ, h⟩
    · exact absurd (by rw [h]; exact mem_insert _ _) h1
    · have h2 : ζ + ((p.side.sign * ρ : ℝ) : ℂ) ∈ openSide p.side := by
        rcases hζ.lt_or_eq with h0 | h0
        · left
          simpa using h0
        · right
          refine ⟨by simp [← h0], ?_⟩
          have h3 : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
          rw [h, h3] at h1
          have h4 : ¬ ρ ≤ p.side.opp.sign * ζ.re := fun h5 => h1 (realPt_mem_flk.2 h5)
          rw [opp_sign] at h4
          rw [Complex.add_re, Complex.ofReal_re, mul_add, ← mul_assoc, hσ, one_mul]
          linarith
      obtain ⟨z, hz, hz0, hz1⟩ := koe_surj hσ hρ h2
      exact ⟨z, hz, hz0, by rw [h, add_right_cancel hz1]⟩
  -- by compactness, up to a time before the escape it is in the image of a smaller disc
  have hcpt : ∀ S ∈ Ico 0 τ, ∃ m, ∀ t ∈ Icc 0 S,
      ∃ z ∈ closedBall (0 : ℂ) (rad m), e.run t = pt (koe p.side.sign ρ z) := by
    intro S hS
    set O : ℕ → Set Sph := fun m => pt '' (koe p.side.sign ρ '' (ball 0 1 ∩ ball 0 (rad m)))
    have hO : ∀ m, IsOpen (O m) := by
      intro m
      refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
      exact SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter isOpen_ball)
        ((sym_koe hσ hρ).diff.mono inter_subset_left) ((sym_koe hσ hρ).inj.mono inter_subset_left)
    have hK : IsCompact (e.run '' Icc 0 S) :=
      isCompact_Icc.image_of_continuousOn ((continuousOn_run e).mono fun t ht =>
        ⟨ht.1, ht.2.trans (hS.2.le.trans hτI.2)⟩)
    have hcov : e.run '' Icc 0 S ⊆ ⋃ m, O m := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, hz, -, hzt⟩ := hin t ⟨ht.1, lt_of_le_of_lt ht.2 hS.2⟩
      obtain ⟨m, hm⟩ := hrad _ (mem_ball_zero_iff.1 hz)
      exact mem_iUnion.2 ⟨m, koe p.side.sign ρ z, ⟨z, ⟨hz, mem_ball_zero_iff.2 hm⟩, rfl⟩, hzt.symm⟩
    have hdir : Directed (· ⊆ ·) O := by
      refine directed_of_isDirected_le fun i j hij => ?_
      exact image_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball (hmono hij))))
    obtain ⟨m, hm⟩ := hK.elim_directed_cover O hO hcov hdir
    refine ⟨m, fun t ht => ?_⟩
    obtain ⟨_, ⟨z, ⟨-, hz⟩, rfl⟩, h⟩ := hm (mem_image_of_mem _ ht)
    exact ⟨z, ball_subset_closedBall hz, h.symm⟩
  -- images before the escape do not meet the first curve
  set Ψ : ℝ → Sph := fun t => p.chart (translate (p.side.sign * ρ : ℝ) (e.run t)) with hΨ
  have hΨoff : ∀ t ∈ Ico 0 τ, Ψ t ∉ c.trace := by
    intro t ht
    obtain ⟨z, hz, hz0, hzt⟩ := hin t ht
    have h1 := koe_mem (s := p.side) hρ hz hz0
    have h2 : Ψ t = p.chart (pt (koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ))) := by
      rw [hΨ]
      dsimp only
      rw [hzt]
      rfl
    rw [h2]
    rcases h1 with h | ⟨h, h'⟩
    · have h3 : p.chart (pt (koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ))) ∈ onSphere p.dom := by
        rw [← N9_8.image_half hp]
        exact mem_image_of_mem _ ⟨_, h, rfl⟩
      exact (N6_6Region.dom_in hp h3).2
    · set ζ := koe p.side.sign ρ z + ((p.side.sign * ρ : ℝ) : ℂ)
      have h3 : pt ζ = realPt ζ.re := congrArg pt (Complex.ext (by simp) (by simp [h]))
      rw [h3]
      exact disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨_, ⟨_, h', rfl⟩, rfl⟩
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
  refine ⟨s', hs', ?_, fun u hu => ?_⟩
  · rw [h3]
    refine ⟨realPt (x + p.side.sign * ρ), ⟨_, ?_, rfl⟩, ?_⟩
    · show 0 < p.side.opp.sign * (x + p.side.sign * ρ)
      have : p.side.opp.sign * (x + p.side.sign * ρ) =
          p.side.opp.sign * x - p.side.sign * p.side.sign * ρ := by rw [opp_sign]; ring
      rw [this, hσ, one_mul]
      linarith
    · rw [hΨ]
      dsimp only
      rw [hxe']
      show p.chart (pt ((x + p.side.sign * ρ : ℝ) : ℂ)) =
        p.chart (pt ((x : ℂ) + ((p.side.sign * ρ : ℝ) : ℂ)))
      push_cast
      rfl
  · obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hu.2)).exists
    obtain ⟨u', hu', hue⟩ := hsb (φ n) u ⟨hu.1, le_of_lt hn⟩
    rw [hue]
    exact hΨoff u' ⟨hu'.1, lt_of_le_of_lt hu'.2 (hSI _).2⟩

end IGBlueprint.Lib.N5_2Fin
