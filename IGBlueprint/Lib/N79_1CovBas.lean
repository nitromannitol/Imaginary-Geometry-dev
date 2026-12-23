import IGBlueprint.Lib.N79_1CovGeo

/-!
# The corner at the exit of a pocket: one base point

`one_base`: for a base point `s ρ` of the pocket coordinate and `R < ρ`, the line of the field from the real point of the base follows any curve which,
read by the launches in the slit coordinate off the ball of radius `R`, agrees with the restriction of the field of the pocket to the outside of the
ball. When the data of the pocket are the constant `C` on the base off this ball, the path of the field with constant data is such a curve
for the restriction of this field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor)
open IGBlueprint.Lib.N61_1 (wdil)

local notation "I" => unitInterval

variable {p : Pocket} {c : Curve} {k C ρ R : ℝ} {s : Side}

theorem lims_of_eventually {d : Steps} {y : ℝ} (h : ∀ᶠ z in 𝓝 y, d.value z = C) : limL d.value y = C ∧ limR d.value y = C :=
  ⟨limL_eq (nhdsWithin_le_nhds h), limR_eq (nhdsWithin_le_nhds h)⟩

/-- Where the data are locally constant, the word has no mark off its root, and the height is the constant. -/
theorem word_flat (hk : 0 < k) {d : Steps} (hd : d.valid) {x z : ℝ} (h : ∀ᶠ y in 𝓝 (z + x), d.value y = C) :
    (z ∈ (d.word k x 0).marks ↔ z = 0) ∧ (z ∉ (d.word k x 0).marks → (d.word k x 0).heights k z = C) := by
  obtain ⟨h1, h2⟩ := lims_of_eventually h
  refine ⟨?_, fun hz => ?_⟩
  · rw [word_marks hd, h1, h2]; simp
  · rw [word_heights hk hd x 0 hz, h2]; ring

theorem fla_ready (hC : C ≠ s.sign * lam k) (hF : FlankWord s.opp 1 (wor s k C)) (hρ : 0 < ρ) : ((fla s C (lam k)).word k (s.sign * ρ) 0).ready := by
  rw [fla_word hC k hρ]
  have h1 := hF.near 0 le_rfl one_pos
  have h2 := hF.opp 0 le_rfl
  refine ready_of_cum (N61_1.ordered_wdil hρ hF.ready.1) fun s' => ?_
  rw [N61_1.cum_wdil_zero hρ]
  cases s <;> cases s'
  · exact h2
  · exact h1
  · exact h1
  · exact h2

theorem lau_field_nest (w : Word) (Q : ℂ → ℂ) (a : ℂ → ℝ) (m : ℕ) (k : ℝ) (h : HField) :
    (lau w Q a).localField (nestOf m) k h = coordField (hCap (rad (1 / 2) m)) Q a (chi k) h := rfl

/-- **One base point.** -/
theorem one_base (hp : p.ofChord c) (hk : flowing k) (h41 : Local41 k) {b : Steps} (hb : b.valid) {u v θ M : ℝ} (hM : 0 < M) (hMR : M < R) (hRρ : R < ρ)
    (hC : C ≠ p.side.sign * lam k) (hF : FlankWord p.side.opp 1 (wor p.side k C))
    (hconst : ∀ x ∈ p.side.ray, M < |x| → (pst hp (b.word k u θ) k).value x = C)
    (hy : p.atReal (p.side.sign * ρ) = v - u) (hvr : (b.word k v θ).ready) (Φ : Fam k (b.word k v θ)) :
    ∃ G : ℂ → ℂ, (Sym 1 fun z => koe p.side.sign ρ (G z)) ∧
      (∀ z' ∈ ball (0:ℂ) 1, 0 ≤ z'.im → R < ‖koe p.side.sign ρ z' + ((p.side.sign * ρ : ℝ) : ℂ)‖ → ∃ z ∈ ball (0:ℂ) 1, 0 ≤ z.im ∧ G z = z') ∧
      ∃ S : ℕ → Fld (offW R) → Curve → Prop,
        (∀ᵐ g ∂(fla p.side C (lam k)).law, ∀ m, S m (restrictField (offW R) g)
          (graphPath k ((fla p.side C (lam k)).word k (p.side.sign * ρ) 0) (shiftField (p.side.sign * ρ) g))) ∧
        ∀ h e m, Φ.good (shiftField (v - u) h) → e.run 0 = pt 0 → e.trace ⊆ closure half → S m (restrictField (offW R) (p.inPocket k h)) e →
          FolK p (p.side.sign * ρ) (v - u) (fun z => koe p.side.sign ρ (G z)) e (graphPath k (b.word k v θ) (shiftField (v - u) h)) (rad 1 m) := by
  have hk0 := hk.1
  have hR : 0 < R := hM.trans hMR
  have hρ : 0 < ρ := hR.trans hRρ
  have hσ := sign_sq p.side
  set x₀ : ℝ := p.side.sign * ρ with hx₀
  have hx₀r : x₀ ∈ p.side.ray := mem_base_ray hρ
  set d := fla p.side C (lam k) with hdd
  have hdv : d.valid := fla_valid _ _ _
  set w₀ := d.word k x₀ 0 with hw₀
  have hwr : w₀.ready := fla_ready hC hF hρ
  obtain ⟨G, hG, hGb, hGR, hsur⟩ := exists_slit p.side hR hRρ
  obtain ⟨F₀, hF₀, hFrel₀⟩ := pocket_sym hp hρ
  rw [← hx₀, hy] at hFrel₀
  set K : ℂ → ℂ := fun z => koe p.side.sign ρ (G z) with hKd
  have hK : Sym 1 K := (sym_koe hσ hρ).comp hG hGb
  have hF' : Sym 1 fun z => F₀ (G z) := hF₀.comp hG hGb
  have hGi : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → 0 ≤ (G z).im := fun z hz hi => hG.nonneg hz hi
  have hKo : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → K z + (x₀ : ℂ) ∈ openSide p.side := fun z hz hi => koe_mem hρ (hGb z hz) (hGi z hz hi)
  have hFrel : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → localCoord p.chart (K z + (x₀ : ℂ)) = F₀ (G z) + ((v - u : ℝ) : ℂ) := fun z hz hi =>
    hFrel₀ _ (hGb z hz) (hGi z hz hi)
  obtain ⟨-, -, -, -, hS⟩ := N5_2L.pocket_chart hp
  refine ⟨G, hK, hsur, ?_⟩
  -- the change of coordinate and the second launch at every radius
  have hex : ∀ m, ∃ (n : ℕ) (T : ℂ → ℂ) (R' : ℝ) (β : ℂ → ℝ), rad (1 / 4) m < R' ∧ R' ≤ 1 ∧ Sym R' T ∧
      (∀ z ∈ ball (0 : ℂ) R', T z ∈ ball (0 : ℂ) 1 ∧ F₀ (G (T z)) = Φ.q m n z) ∧
      (∀ w ∈ closedBall (0 : ℂ) (rad 1 m), ∃ z ∈ ball (0 : ℂ) (rad (3 / 4) m), T z = w) ∧
      Lift (ball 0 R') (fun z => K (T z)) β ∧ (∀ x : ℝ, |x| < R' → β x = 0) ∧
      ∀ᵐ g ∂w₀.field k,
        Φ.G m n ((lau w₀ (fun z => K (T z)) β).localField (nestOf m) k g) =
          (lau w₀ (fun z => K (T z)) β).segment (nestOf m) (graphPath k w₀ g) := by
    intro m
    obtain ⟨n, T, R', hR', hR1, hT, hTF, hon⟩ := exists_pair (q := Φ.q m) (Φ.sym m)
      (Φ.dense m) hF' (rad_pos le_rfl m) (rad_lt (θ := 3 / 4) (θ' := 1) (by norm_num) m)
      (rad_lt (θ := 1 / 4) (θ' := 3 / 4) (by norm_num) m) (rad_lt_one (by norm_num) m)
    have hE : Sym R' (fun z => K (T z)) := hK.comp hT fun z hz => (hTF z hz).1
    obtain ⟨β, hβ, hβ0⟩ := hE.exists_lift
    refine ⟨n, T, R', β, hR', hR1, hT, hTF, hon, hβ, hβ0, ?_⟩
    have hQR : Sym R' (Φ.q m n) := (Φ.sym m n).mono hT.pos hR1
    have haR : Lift (ball 0 R') (Φ.q m n) (Φ.a m n) := lift_mono (Φ.lift m n) (ball_subset_ball hR1)
    have ha0 : ∀ x : ℝ, |x| < R' → Φ.a m n x = 0 := fun x hx => Φ.lift0 m n x (hx.trans_le hR1)
    have hr3 := rad_pos (θ := 1 / 4) (by norm_num) m
    have hvA : (lau (b.word k v θ) (Φ.q m n) (Φ.a m n)).valid (nestOf m) := lau_valid hQR hr3 hR' hvr haR
    have hvB : (lau w₀ (fun z => K (T z)) β).valid (nestOf m) := lau_valid hE hr3 hR' hwr hβ
    have hmat : (lau (b.word k v θ) (Φ.q m n) (Φ.a m n)).matchesOn (nestOf m) k (lau w₀ (fun z => K (T z)) β) := by
      refine lau_matches hR' haR ha0 hβ hβ0 k fun x hx => ?_
      have hxR : |x| < R' := hx.trans hR'
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) R' := Sym.mem_ball_real.2 hxR
      have h1 := (hTF x hxb).1
      have h2 : 0 ≤ (T x).im := (hT.real x hxR).ge
      have h3 := hFrel (T x) h1 h2
      rw [(hTF x hxb).2] at h3
      have hEx : K (T x) = ((K (T x)).re : ℂ) := hE.real_eq hxR
      have hKoff : R < ‖K (T x) + (x₀ : ℂ)‖ := hGR _ h1
      have hKm := hKo _ h1 h2
      set e : ℝ := (K (T x)).re with he
      rw [hEx, ← Complex.ofReal_add] at hKoff hKm
      rw [Complex.norm_real, Real.norm_eq_abs] at hKoff
      have h4 : e + x₀ ∈ p.side.ray := by
        rcases hKm with h | ⟨-, h⟩
        · rw [Complex.ofReal_im] at h
          exact absurd h (lt_irrefl _)
        · rw [Complex.ofReal_re] at h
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
      show ((Φ.q m n x).re ∈ (b.word k v θ).marks ↔ e ∈ w₀.marks) ∧
        ((Φ.q m n x).re ∉ (b.word k v θ).marks → (b.word k v θ).heights k (Φ.q m n x).re = w₀.heights k e)
      rw [h6]
      obtain ⟨m1, m2⟩ := pword_match hp hk0 hb u θ hρ hy h4
      have hop : ∀ᶠ y in 𝓝 (e + x₀), y ∈ p.side.ray ∧ M < |y| :=
        (eventually_of_mem ((ray_open p.side).mem_nhds h4) fun _ h => h).and (continuous_abs.continuousAt.eventually (lt_mem_nhds (hMR.trans hKoff)))
      obtain ⟨a1, a2⟩ := word_flat (C := C) hk0 (pst_valid hp (b.word k u θ) k) (x := x₀) (z := e) (hop.mono fun y hy => hconst y hy.1 hy.2)
      obtain ⟨b1, b2⟩ := word_flat (C := C) hk0 hdv (x := x₀) (z := e) (hop.mono fun y hy => ite_eq_left hy.1)
      refine ⟨m1.trans (a1.trans b1.symm), fun hn => (m2 hn).trans ?_⟩
      have hn' := fun h => hn (m1.2 h)
      exact (a2 hn').trans (b2 fun h => hn' (a1.2 (b1.1 h))).symm
    exact ae_graph hk0 hwr.1
      (agree_other hk0 h41 hvA hvB hmat (Φ.meas m n) (Φ.agree m n)).1
  choose n T R' β hR' hR1 hT hTF hon hβ hβ0 hag using hex
  have hE : ∀ m, Sym (R' m) (fun z => K (T m z)) := fun m => hK.comp (hT m) fun z hz => (hTF m z hz).1
  have hcap : ∀ m, points (hCap (rad (1 / 2) m)) ⊆ IGBlueprint.H ∩ ball (0:ℂ) (R' m) := fun m => by
    rw [points_hCap]; exact halfDisk_sub _ ((rad_lt (by norm_num) m).trans (hR' m)).le
  -- the launch reads the field off the ball
  have hloc : ∀ m (g : HField), (lau w₀ (fun z => K (T m z)) (β m)).localField (nestOf m) k (shiftField x₀ g) =
      coordField (hCap (rad (1 / 2) m)) (fun z => K (T m z) + (x₀:ℂ)) (β m) (chi k) (restrictField (offW R) g) := by
    intro m g
    have hsb : points (hCap (rad (1 / 2) m)) ⊆ ball (0:ℂ) (R' m) := (hcap m).trans inter_subset_right
    have hup : MapsTo (fun z => K (T m z)) (points (hCap (rad (1 / 2) m))) (points hWin) := fun z hz => (hE m).up z (hcap m hz).2 (hcap m hz).1
    have h1 : shiftField x₀ g = coordField hWin (fun z => z + (x₀ : ℂ)) (fun _ => 0) (chi k) g := (coordField_scale hWin _ (chi k) g).symm
    have hd2 : DifferentiableOn ℂ (fun z => K (T m z) + (x₀:ℂ)) (points (hCap (rad (1 / 2) m))) := ((hE m).diff.mono hsb).add_const _
    have hi2 : InjOn (fun z => K (T m z) + (x₀:ℂ)) (points (hCap (rad (1 / 2) m))) := fun z hz w hw h => (hE m).inj (hsb hz) (hsb hw) (add_right_cancel h)
    have hm2 : MapsTo (fun z => K (T m z) + (x₀:ℂ)) (points (hCap (rad (1 / 2) m))) (points (offW R)) := fun z hz =>
      ⟨hGR _ (hTF m z (hsb hz)).1, shift_mapsTo x₀ (hup hz)⟩
    rw [lau_field_nest, h1, N14_1.coordField_restrict_ambient (offW_le R) (chi k) hd2 hi2 hm2 ((hβ m).1.mono hsb)]
    exact N14_1.coordField_comp_on (chi k) (shift_diff x₀).differentiableOn (shift_injOn x₀) (shift_mapsTo x₀) continuousOn_const ((hE m).diff.mono hsb)
      ((hE m).inj.mono hsb) hup ((hβ m).1.mono hsb) (fun _ _ => rfl) (fun z _ => zero_add _) g
  refine ⟨fun m X e => Φ.G m (n m) (coordField (hCap (rad (1 / 2) m)) (fun z => K (T m z) + (x₀:ℂ)) (β m) (chi k) X) =
    (lau w₀ (fun z => K (T m z)) (β m)).segment (nestOf m) e, ?_, ?_⟩
  · have h1 : d.law.map (shiftField x₀) = w₀.field k := by
      have h2 := (N62_6Fin.Qk.law_mvf hk hdv x₀ 0).2
      rw [← h2]; exact congrArg (fun f => d.law.map f) (funext fun h => (mvf_zero k x₀ h).symm)
    have h3 := ae_all_iff.2 hag
    rw [← h1] at h3
    filter_upwards [ae_of_ae_map (measurable_shiftField x₀).aemeasurable h3] with g hg m
    rw [← hloc]; exact hg m
  · intro h e m hgood he0 he hSe
    obtain ⟨hd0, hd, hsegd⟩ := hgood
    have hQR : Sym (R' m) (Φ.q m (n m)) := (Φ.sym m (n m)).mono (hT m).pos (hR1 m)
    have haR : Lift (ball 0 (R' m)) (Φ.q m (n m)) (Φ.a m (n m)) := lift_mono (Φ.lift m (n m)) (ball_subset_ball (hR1 m))
    refine folK_of_segments hp hK hKo hFrel hQR (hT m) (rad_pos (by norm_num) m)
      (rad_lt (θ := 1 / 2) (by norm_num) m) (rad_lt (by norm_num) m) (hR' m) (hTF m) (hon m) hvr hwr haR
      (hβ m) he0 he hd0 hd ?_
    have hread := read_eq hp hQR (hE m) haR (hβ m)
      (by simpa using Φ.lift0 m (n m) 0 (by simp))
      (by simpa using hβ0 m 0 (by simpa using (hT m).pos)) hx₀r (y₀ := v - u)
      (fun z hz => by
        have h1 := (hTF m z hz.2).1
        have hz0 : (0 : ℝ) < z.im := hz.1
        rw [hFrel _ h1 ((hT m).nonneg hz.2 hz0.le), (hTF m z hz.2).2])
      (hcap m) k h
    have h5 := hloc m (p.inPocket k h)
    rw [lau_field_nest] at h5
    exact (hsegd m (n m)).symm.trans ((congrArg (Φ.G m (n m)) (hread.trans h5)).trans hSe)

end IGBlueprint.Lib.N79_1Cov
