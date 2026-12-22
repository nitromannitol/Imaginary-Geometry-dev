import IGBlueprint.Lib.N5_2FinQ
import IGBlueprint.Lib.N5_4FinLand

/-! # Equal segments carry the end of a line

`c` is a curve in the closed upper half plane that stays in the image of the symmetric chart `K`
until it reaches the pole, `d` is a curve that ends at the pole, and in every coordinate disc the
two curves have equal segments. Then `d` passes through the image of the pole. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

/-- The curve `d` follows `c` in the coordinate `K` on the disc of radius `r`. -/
def Tracks (ψ : Sph → Sph) (K : ℂ → ℂ) (c d : Curve) (r : ℝ) : Prop :=
  (∀ S ∈ I, (∀ t ∈ Icc 0 S, ∃ z ∈ closedBall (0 : ℂ) r, c.run t = pt (K z)) →
    ∃ s ∈ I, d.run s = ψ (c.run S)) ∧
  ((∀ t ∈ I, ∃ z ∈ closedBall (0 : ℂ) r, c.run t = pt (K z)) → d.run 1 ≠ pole)

/-- **Equal segments in one coordinate disc.** -/
theorem tracks_of_segments {ψ : Sph → Sph} {K F Q T : ℂ → ℂ} (hK : Sym 1 K)
    (hψ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ (pt (K z)) = pt (F z))
    {R r r₁ r₂ r₃ : ℝ} (hQ : Sym R Q) (hT : Sym R T) (h₁ : 0 < r₁) (h₂ : r₁ < r₂)
    (h₃ : r₂ < r₃) (hR : r₃ < R)
    (hTF : ∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Q z)
    (hon : ∀ w ∈ closedBall (0 : ℂ) r, ∃ z ∈ ball (0 : ℂ) r₁, T z = w)
    {w v : Word} (hw : w.ready) (hv : v.ready) {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a)
    (hb : Lift (ball 0 R) (fun z => K (T z)) b) {c d : Curve}
    (hc0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) (hd0 : d.run 0 = pt 0)
    (hd : d.trace ⊆ closure half)
    (h : (lau w Q a).segment (nst r₁ r₂ r₃) d =
      (lau v (fun z => K (T z)) b).segment (nst r₁ r₂ r₃) c) :
    Tracks ψ K c d r := by
  have hE : Sym R (fun z => K (T z)) := hK.comp hT fun z hz => (hTF z hz).1
  have hr1R : r₁ < R := (h₂.trans h₃).trans hR
  constructor
  · intro S hS hin
    obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, -⟩ := segment_step hQ hE h₁ h₂ h₃ hR hw hv ha hb hc0 hc hd0
      hd h hS fun t ht => by
        obtain ⟨y, hy, hyt⟩ := hin t ht
        obtain ⟨x, hx, rfl⟩ := hon y hy
        exact ⟨x, hx, hyt⟩
    have hzR : z ∈ ball (0 : ℂ) R := cdisk_sub_ball hr1R hz
    refine ⟨s, hs, ?_⟩
    rw [hz1, hz2, hψ _ (hTF z hzR).1 (hT.nonneg hzR hz.1), (hTF z hzR).2]
  · intro hin hp
    obtain ⟨c1, c2, c3⟩ := launch_facts hE h₁ h₂ h₃ hR hv hb hc0 hc
    obtain ⟨d1, d2, d3⟩ := launch_facts hQ h₁ h₂ h₃ hR hw ha hd0 hd
    set σ := d.firstTime ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace) with hσ
    have hσI := N15_3G1Cut.firstTime_mem d ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace)
    have h3 : 0 < r₃ := (h₁.trans h₂).trans h₃
    have hval := lau_valid (r₁ := r₁) (r₂ := r₂) hQ h3 hR hw ha
    have hcl : IsClosed ((lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace) :=
      N4_1.isClosed_E (nst_valid h₁ h₂ h₃) hval
    have hone : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    rcases eq_or_ne σ 1 with h1 | h1
    · obtain ⟨z, -, hz⟩ := d3 1 ⟨zero_le_one, h1.ge⟩
      rw [hp] at hz
      exact OnePoint.infty_ne_coe _ hz
    · -- the second curve meets the edge
      have hhit : d.run σ ∈ (lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace :=
        (N5_4Fin.firstTime_hit hcl d).2.resolve_right h1
      obtain ⟨x, hx, hxe⟩ := hhit
      obtain ⟨u, hu, rfl⟩ := mem_arc_trace hx
      have hn := norm_arcF h₁.le u
      obtain ⟨s, hs, e1, -⟩ := fol_through d1 c1 h (t := σ) ⟨hσI.1, le_rfl⟩
      obtain ⟨z, hz, hzs⟩ := c3 s hs
      obtain ⟨y, hy, hys⟩ := hin s ⟨hs.1, hs.2.trans (N15_3G1Cut.firstTime_mem c _).2⟩
      obtain ⟨x', hx', rfl⟩ := hon y hy
      obtain ⟨z', hz', hzd⟩ := d3 σ ⟨hσI.1, le_rfl⟩
      rw [hzs, hzd, c2 z hz, d2 z' hz'] at e1
      have e2 : z = z' := OnePoint.coe_injective e1
      have hball : ∀ q ∈ cdisk r₁, q ∈ ball (0 : ℂ) R := fun q hq => cdisk_sub_ball hr1R hq
      have hx'R : x' ∈ ball (0 : ℂ) R := ball_subset_ball hr1R.le hx'
      have e3 : z = x' := hE.inj (hball z hz) hx'R
        (OnePoint.coe_injective (hzs.symm.trans hys))
      have e4 : arcF r₁ u = z' := hQ.inj (by
        rw [mem_ball_zero_iff, hn]; exact hr1R) (hball z' hz')
        (OnePoint.coe_injective (hxe.trans hzd))
      rw [← e2, e3] at e4
      rw [e4] at hn
      have := mem_ball_zero_iff.1 hx'
      linarith

/-- **The second curve passes through the image of the pole.** -/
theorem pole_mem {ψ : Sph → Sph} (hψ : Continuous ψ) {K : ℂ → ℂ} (hK : Sym 1 K) {rad : ℕ → ℝ}
    (hmono : Monotone rad) (hrad : ∀ x < 1, ∃ m, x < rad m) {c d : Curve}
    (hc0 : c.run 0 = pt 0)
    (hc : ∀ p ∈ c.trace, p = pole ∨ ∃ z ∈ ball (0 : ℂ) 1, p = pt (K z)) (hd1 : d.run 1 = pole)
    (htr : ∀ m, Tracks ψ K c d (rad m)) : ψ pole ∈ d.trace := by
  -- by compactness, up to a time before the pole the first curve is in a smaller disc
  have hcpt : ∀ S ∈ I, (∀ t ∈ Icc 0 S, c.run t ≠ pole) → ∃ m, ∀ t ∈ Icc 0 S,
      ∃ z ∈ closedBall (0 : ℂ) (rad m), c.run t = pt (K z) := by
    intro S hS hne
    set O : ℕ → Set Sph := fun m => pt '' (K '' (ball 0 1 ∩ ball 0 (rad m)))
    have hO : ∀ m, IsOpen (O m) := by
      intro m
      refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
      exact SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter isOpen_ball)
        (hK.diff.mono inter_subset_left) (hK.inj.mono inter_subset_left)
    have hsub : Icc 0 S ⊆ I := fun t ht => ⟨ht.1, ht.2.trans hS.2⟩
    have hKc : IsCompact (c.run '' Icc 0 S) :=
      isCompact_Icc.image_of_continuousOn ((continuousOn_run c).mono hsub)
    have hcov : c.run '' Icc 0 S ⊆ ⋃ m, O m := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, hz, hzt⟩ := (hc _ ⟨t, hsub ht, rfl⟩).resolve_left (hne t ht)
      obtain ⟨m, hm⟩ := hrad _ (mem_ball_zero_iff.1 hz)
      exact mem_iUnion.2 ⟨m, K z, ⟨z, ⟨hz, mem_ball_zero_iff.2 hm⟩, rfl⟩, hzt.symm⟩
    have hdir : Directed (· ⊆ ·) O := by
      refine directed_of_isDirected_le fun i j hij => ?_
      exact image_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball (hmono hij))))
    obtain ⟨m, hm⟩ := hKc.elim_directed_cover O hO hcov hdir
    refine ⟨m, fun t ht => ?_⟩
    obtain ⟨_, ⟨z, ⟨-, hz⟩, rfl⟩, h⟩ := hm (mem_image_of_mem _ ht)
    exact ⟨z, ball_subset_closedBall hz, h.symm⟩
  have hone : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  -- the first time at the pole
  obtain ⟨hτI, hτ⟩ := N5_4Fin.firstTime_hit (U := {pole}) isClosed_singleton c
  set τ := c.firstTime {pole} with hτd
  have hbef : ∀ t ∈ Ico 0 τ, c.run t ≠ pole := by
    intro t ht h
    exact not_lt.2 (N4_1.firstTime_le ⟨ht.1, ht.2.le.trans hτI.2⟩ (show c.run t ∈ ({pole} : Set Sph) from h)) ht.2
  have hτp : c.run τ = pole := by
    rcases hτ with h | h
    · exact h
    · by_contra hn
      rw [h] at hn hbef
      obtain ⟨m, hm⟩ := hcpt 1 hone fun t ht => by
        rcases ht.2.lt_or_eq with h1 | h1
        · exact hbef t ⟨ht.1, h1⟩
        · rwa [h1]
      exact (htr m).2 hm hd1
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun h => ?_
    rw [← h, hc0] at hτp
    exact OnePoint.coe_ne_infty _ hτp
  obtain ⟨S, -, hSlt, hSlim⟩ := exists_seq_strictMono_tendsto' hτ0
  have hSI : ∀ n, S n ∈ I := fun n => ⟨(hSlt n).1.le, (hSlt n).2.le.trans hτI.2⟩
  have hstep : ∀ n, ψ (c.run (S n)) ∈ d.trace := by
    intro n
    obtain ⟨m, hm⟩ := hcpt (S n) (hSI n) fun t ht =>
      hbef t ⟨ht.1, lt_of_le_of_lt ht.2 (hSlt n).2⟩
    obtain ⟨s, hs, h⟩ := (htr m).1 (S n) (hSI n) hm
    exact ⟨s, hs, h⟩
  have hlim : Tendsto (fun n => ψ (c.run (S n))) atTop (𝓝 (ψ pole)) := by
    rw [← hτp]
    exact (hψ.tendsto _).comp ((continuousOn_run c τ hτI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hSlim, Eventually.of_forall hSI⟩))
  exact (N37_3.isCompact_trace d).isClosed.mem_of_tendsto hlim (Eventually.of_forall hstep)

end IGBlueprint.Lib.ExtWangWuLevel
