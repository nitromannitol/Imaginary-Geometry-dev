import IGBlueprint.Lib.N5_2FinQ

/-!
# Node 6.3, final assembly: the second line follows the path of the pocket field

Node 5.2's parts O and Q give the following relation up to the escape beyond the flank; here it is
used up to any time at which the pocket path is still in the domain of the Koebe coordinate, and for
a word from the base point which is only ready.

* `reach_point`: the second curve reaches the image of the end of the followed part;
* `follow_kernel`: almost surely the second line follows the pocket path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

variable {p : Pocket} {c : Curve}

/-- **The second curve reaches the image of the end of the followed part**, and before it only visits
images of earlier points (`N5_2FinO.reach_bank` for a general time). -/
theorem reach_point (hp : p.ofChord c) {ρ y₀ : ℝ} (hρ : 0 < ρ) {rad : ℕ → ℝ} (hmono : Monotone rad)
    (hrad : ∀ x < 1, ∃ m, x < rad m) {e d : Curve}
    (he : e.trace ⊆ closure half) {τ : ℝ} (hτ0 : 0 < τ) (hτI : τ ∈ I)
    (hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ e.run t = pt (koe p.side.sign ρ z))
    (hfol : ∀ m, Follows p ρ y₀ e d (rad m)) :
    ∃ s ∈ I, translate y₀ (d.run s) = p.chart (translate (p.side.sign * ρ : ℝ) (e.run τ)) ∧
      ∀ u ∈ Ico 0 s, ∃ u' ∈ Ico 0 τ,
        translate y₀ (d.run u) = p.chart (translate (p.side.sign * ρ : ℝ) (e.run u')) := by
  have hσ := sign_sq' p.side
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
  set Ψ : ℝ → Sph := fun t => p.chart (translate (p.side.sign * ρ : ℝ) (e.run t)) with hΨ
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

/-- **The second line follows the pocket path** (`N5_2FinQ.key_kernel` before its last step, with
readiness of the two words in place of legality over the base). -/
theorem follow_kernel (hp : p.ofChord c) {k : ℝ}
    (hk0 : 0 < k) (h41 : Local41 k) {b : Steps} (hb : b.valid) {u v θ ρ : ℝ} (hρ : 0 < ρ)
    (hy : p.atReal (p.side.sign * ρ) = v - u) (hvr : (b.word k v θ).ready)
    (hwr : (pword hp (b.word k u θ) k ρ).ready)
    (Φ : Fam k (b.word k v θ)) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights (b.word k u θ) k)
      (p.changes (b.word k u θ)))
    (hgood : ∀ᵐ h ∂μ, Φ.good (shiftField (v - u) h)) :
    ∀ᵐ h ∂μ,
      (graphPath k (pword hp (b.word k u θ) k ρ)
        (shiftField (p.side.sign * ρ) (p.inPocket k h))).run 0 = pt 0 ∧
      (graphPath k (pword hp (b.word k u θ) k ρ)
        (shiftField (p.side.sign * ρ) (p.inPocket k h))).trace ⊆ closure half ∧
      ∀ m, Follows p ρ (v - u) (graphPath k (pword hp (b.word k u θ) k ρ)
        (shiftField (p.side.sign * ρ) (p.inPocket k h)))
        (graphPath k (b.word k v θ) (shiftField (v - u) h)) (rad 1 m) := by
  set wh := pword hp (b.word k u θ) k ρ with hwh
  set x₀ : ℝ := p.side.sign * ρ with hx₀
  have hσ := sign_sq p.side
  have hx₀r : x₀ ∈ p.side.ray := mem_base_ray hρ
  obtain ⟨hHm, hlaw⟩ := pocket_law hp hk0 (b.word k u θ) ρ hG
  rw [← hx₀, ← hwh] at hlaw
  have hHa : AEMeasurable (fun h => shiftField x₀ (p.inPocket k h)) μ :=
    ((measurable_shiftField x₀).comp hHm).aemeasurable
  obtain ⟨F, hF, hFrel⟩ := pocket_sym hp hρ
  rw [← hx₀, hy] at hFrel
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  -- the change of coordinate and the second launch at every radius
  have hex : ∀ m, ∃ (n : ℕ) (T : ℂ → ℂ) (R : ℝ) (β : ℂ → ℝ), rad (1 / 4) m < R ∧ R ≤ 1 ∧ Sym R T ∧
      (∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Φ.q m n z) ∧
      (∀ w ∈ closedBall (0 : ℂ) (rad 1 m), ∃ z ∈ ball (0 : ℂ) (rad (3 / 4) m), T z = w) ∧
      Lift (ball 0 R) (fun z => koe p.side.sign ρ (T z)) β ∧ (∀ x : ℝ, |x| < R → β x = 0) ∧
      ∀ᵐ g ∂wh.field k,
        Φ.G m n ((lau wh (fun z => koe p.side.sign ρ (T z)) β).localField (nestOf m) k g) =
          (lau wh (fun z => koe p.side.sign ρ (T z)) β).segment (nestOf m) (graphPath k wh g) := by
    intro m
    obtain ⟨n, T, R, hR, hR1, hT, hTF, hon⟩ := exists_pair (q := Φ.q m) (Φ.sym m)
      (Φ.dense m) hF (rad_pos le_rfl m) (rad_lt (θ := 3 / 4) (θ' := 1) (by norm_num) m)
      (rad_lt (θ := 1 / 4) (θ' := 3 / 4) (by norm_num) m) (rad_lt_one (by norm_num) m)
    have hE : Sym R (fun z => koe p.side.sign ρ (T z)) :=
      (sym_koe hσ hρ).comp hT fun z hz => (hTF z hz).1
    obtain ⟨β, hβ, hβ0⟩ := hE.exists_lift
    refine ⟨n, T, R, β, hR, hR1, hT, hTF, hon, hβ, hβ0, ?_⟩
    have hQR : Sym R (Φ.q m n) := (Φ.sym m n).mono hT.pos hR1
    have haR : Lift (ball 0 R) (Φ.q m n) (Φ.a m n) := lift_mono (Φ.lift m n) (ball_subset_ball hR1)
    have ha0 : ∀ x : ℝ, |x| < R → Φ.a m n x = 0 := fun x hx => Φ.lift0 m n x (hx.trans_le hR1)
    have hr3 := rad_pos (θ := 1 / 4) (by norm_num) m
    have hvA : (lau (b.word k v θ) (Φ.q m n) (Φ.a m n)).valid (nestOf m) := lau_valid hQR hr3 hR hvr haR
    have hvB : (lau wh (fun z => koe p.side.sign ρ (T z)) β).valid (nestOf m) :=
      lau_valid hE hr3 hR hwr hβ
    have hmat : (lau (b.word k v θ) (Φ.q m n) (Φ.a m n)).matchesOn (nestOf m) k
        (lau wh (fun z => koe p.side.sign ρ (T z)) β) := by
      refine lau_matches hR haR ha0 hβ hβ0 k fun x hx => ?_
      have hxR : |x| < R := hx.trans hR
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) R := Sym.mem_ball_real.2 hxR
      have h1 := (hTF x hxb).1
      have h2 : 0 ≤ (T x).im := (hT.real x hxR).ge
      have h3 := hFrel (T x) h1 h2
      rw [(hTF x hxb).2] at h3
      have hEx : koe p.side.sign ρ (T x) = ((koe p.side.sign ρ (T x)).re : ℂ) := hE.real_eq hxR
      set e : ℝ := (koe p.side.sign ρ (T x)).re with he
      have h4 : e + x₀ ∈ p.side.ray := by
        rcases koe_mem (s := p.side) hρ h1 h2 with h | ⟨-, h⟩
        · rw [hEx, ← Complex.ofReal_add, Complex.ofReal_im] at h
          exact absurd h (lt_irrefl _)
        · rw [hEx, ← Complex.ofReal_add, Complex.ofReal_re] at h
          exact h
      have h5 : localCoord p.chart (((e + x₀ : ℝ) : ℂ)) = (p.atReal (e + x₀) : ℂ) := by
        show value (p.chart (realPt (e + x₀))) = _
        rw [hS _ h4]
        rfl
      rw [hEx, ← Complex.ofReal_add, h5] at h3
      have h6 : (Φ.q m n x).re = p.atReal (e + x₀) - (v - u) := by
        have := congrArg Complex.re h3
        rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at this
        linarith
      show ((Φ.q m n x).re ∈ (b.word k v θ).marks ↔ e ∈ wh.marks) ∧
        ((Φ.q m n x).re ∉ (b.word k v θ).marks → (b.word k v θ).heights k (Φ.q m n x).re = wh.heights k e)
      rw [h6]
      exact pword_match hp hk0 hb u θ hρ hy h4
    exact ae_graph hk0 hwr.1
      (agree_other hk0 h41 hvA hvB hmat (Φ.meas m n) (Φ.agree m n)).1
  choose n T R β hR hR1 hT hTF hon hβ hβ0 hag using hex
  -- the path of the pocket field
  have hgeo := ae_graph hk0 hwr.1 (N4_1.ae_paired_geom hk0 hwr.1)
  have hall : ∀ᵐ g ∂wh.field k,
      ((graphPath k wh g).start = pt 0 ∧ (graphPath k wh g).trace ⊆ closure half) ∧
      ∀ m, Φ.G m (n m) ((lau wh (fun z => koe p.side.sign ρ (T m z)) (β m)).localField
          (nestOf m) k g) =
        (lau wh (fun z => koe p.side.sign ρ (T m z)) (β m)).segment (nestOf m) (graphPath k wh g) :=
    hgeo.and (ae_all_iff.2 hag)
  rw [← hlaw] at hall
  filter_upwards [ae_of_ae_map hHa hall, hgood] with h h1 h2
  obtain ⟨⟨he0, he⟩, hseg⟩ := h1
  obtain ⟨hd0, hd, hsegd⟩ := h2
  set d := graphPath k (b.word k v θ) (shiftField (v - u) h) with hdef
  set e := graphPath k wh (shiftField x₀ (p.inPocket k h)) with hedef
  have hfol : ∀ m, Follows p ρ (v - u) e d (rad 1 m) := by
    intro m
    have hQR : Sym (R m) (Φ.q m (n m)) := (Φ.sym m (n m)).mono (hT m).pos (hR1 m)
    have haR : Lift (ball 0 (R m)) (Φ.q m (n m)) (Φ.a m (n m)) :=
      lift_mono (Φ.lift m (n m)) (ball_subset_ball (hR1 m))
    have hE : Sym (R m) (fun z => koe p.side.sign ρ (T m z)) :=
      (sym_koe hσ hρ).comp (hT m) fun z hz => (hTF m z hz).1
    refine follows_of_segments hp hρ hFrel hQR (hT m) (rad_pos (by norm_num) m)
      (rad_lt (θ := 1 / 2) (by norm_num) m) (rad_lt (by norm_num) m) (hR m) (hTF m) (hon m) hvr hwr haR
      (hβ m) he0 he hd0 hd ?_
    have hread := read_eq hp hQR hE haR (hβ m)
      (by simpa using Φ.lift0 m (n m) 0 (by simp))
      (by simpa using hβ0 m 0 (by simpa using (hT m).pos)) hx₀r (y₀ := v - u)
      (fun z hz => by
        have h1 := (hTF m z hz.2).1
        have hz0 : (0 : ℝ) < z.im := hz.1
        rw [hFrel _ h1 ((hT m).nonneg hz.2 hz0.le), (hTF m z hz.2).2])
      (V := hCap (rad (1 / 2) m)) (by
        rw [points_hCap]
        exact halfDisk_sub _ ((rad_lt (by norm_num) m).trans (hR m)).le) k h
    exact (hsegd m (n m)).symm.trans ((congrArg (Φ.G m (n m)) hread).trans (hseg m))
  exact ⟨he0, he, hfol⟩

end IGBlueprint.Lib.N6_3Fin
