import IGBlueprint.Lib.N5_2FinP

/-!
# Node 5.2, final assembly, part Q: the second line reaches the holder of every pocket at its seed

`key_kernel`: under the law of a field whose reading in a pocket of a tame curve is the Gaussian
field of that pocket, the path of the shifted field first meets the curve off the closed ray of the
pocket side, provided its word is legal over the base.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest

/-- The countable family of launches of the word `w`, with its graph maps. -/
structure Fam (k : ℝ) (w : Word) where
  q : ℕ → ℕ → ℂ → ℂ
  a : ℕ → ℕ → ℂ → ℝ
  G : ∀ m : ℕ, ℕ → Fld (nestOf m).middle.inside → Curve
  sym : ∀ m n, Sym 1 (q m n)
  dense : ∀ m, ∀ F : ℂ → ℂ, Sym 1 F → ∀ ε > 0, ∃ n, ∀ z ∈ closedBall (0 : ℂ) (rad (1 / 4) m),
    ‖q m n z - F z‖ < ε
  lift : ∀ m n, Lift (ball 0 1) (q m n) (a m n)
  lift0 : ∀ m n, ∀ x : ℝ, |x| < 1 → a m n x = 0
  meas : ∀ m n, Measurable (G m n)
  agree : ∀ m n, (lau w (q m n) (a m n)).agreement (nestOf m) k (G m n)

theorem nonempty_fam {k : ℝ} (h41 : Local41 k) {w : Word} (hw : w.ready) : Nonempty (Fam k w) := by
  obtain ⟨q, a, G, h1, h2, h3, h4, h5, h6⟩ := exists_fam h41 hw
  exact ⟨⟨q, a, G, h1, h2, h3, h4, h5, h6⟩⟩

/-- The field `h` is regular for the family: its path is a path from the origin in the closed half
plane, and every graph map of the family recovers the segments. -/
def Fam.good {k : ℝ} {w : Word} (Φ : Fam k w) (h : HField) : Prop :=
  (graphPath k w h).run 0 = pt 0 ∧ (graphPath k w h).trace ⊆ closure half ∧
    ∀ m n, Φ.G m n ((lau w (Φ.q m n) (Φ.a m n)).localField (nestOf m) k h) =
      (lau w (Φ.q m n) (Φ.a m n)).segment (nestOf m) (graphPath k w h)

theorem Fam.ae_good {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (Φ : Fam k w) :
    ∀ᵐ h ∂w.field k, Φ.good h := by
  have h1 := ae_graph hk hw (N4_1.ae_paired_geom hk hw)
  have h2 : ∀ᵐ h ∂w.field k, ∀ m n,
      Φ.G m n ((lau w (Φ.q m n) (Φ.a m n)).localField (nestOf m) k h) =
        (lau w (Φ.q m n) (Φ.a m n)).segment (nestOf m) (graphPath k w h) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_graph hk hw (Φ.agree m n).1
  filter_upwards [h1, h2] with h h1 h2
  exact ⟨h1.1, h1.2, h2⟩

variable {p : Pocket} {c : Curve}

/-- **The second line reaches the holder arc of the pocket.** -/
theorem key_kernel (hp : p.ofChord c) (ht : Tame c) (hl : p.last < 1 ∨ c.run 1 = pole) {k : ℝ}
    (hk : flowing k) (h41 : Local41 k) {b : Steps} (hb : b.valid) {u v θ ρ : ℝ} (hρ : 0 < ρ)
    (hy : p.atReal (p.side.sign * ρ) = v - u)
    (hleg : ∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base → -2 < (b.word k v θ).cum s |x|)
    (Φ : Fam k (b.word k v θ)) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights (b.word k u θ) k)
      (p.changes (b.word k u θ)))
    (hgood : ∀ᵐ h ∂μ, Φ.good (shiftField (v - u) h)) :
    ∀ᵐ h ∂μ, Hits (v - u) (flk p.side 0) c (graphPath k (b.word k v θ) (shiftField (v - u) h)) := by
  have hk0 := hk.1
  have hflank := pword_flank hp hk0 hb u θ hρ hy hleg
  have hvr := ready_of_base hp hk0 hb u θ hρ hy hleg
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
      lau_valid hE hr3 hR hflank.ready hβ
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
    exact ae_graph hk0 hflank.ready.1
      (agree_other hk0 h41 hvA hvB hmat (Φ.meas m n) (Φ.agree m n)).1
  choose n T R β hR hR1 hT hTF hon hβ hβ0 hag using hex
  -- the path of the pocket field
  have hesc : ∀ᵐ g ∂wh.field k, Esc p.side.opp ρ (graphPath k wh g) := by
    have h1 := ae_esc hk hflank
    have h2 := N15_6.hasLawOn_graphPath hk0 hflank.ready.1
    rw [← h2.2] at h1
    exact ae_of_ae_map h2.1 h1
  have hgeo := ae_graph hk0 hflank.ready.1 (N4_1.ae_paired_geom hk0 hflank.ready.1)
  have hall : ∀ᵐ g ∂wh.field k, Esc p.side.opp ρ (graphPath k wh g) ∧
      ((graphPath k wh g).start = pt 0 ∧ (graphPath k wh g).trace ⊆ closure half) ∧
      ∀ m, Φ.G m (n m) ((lau wh (fun z => koe p.side.sign ρ (T m z)) (β m)).localField
          (nestOf m) k g) =
        (lau wh (fun z => koe p.side.sign ρ (T m z)) (β m)).segment (nestOf m) (graphPath k wh g) :=
    hesc.and (hgeo.and (ae_all_iff.2 hag))
  rw [← hlaw] at hall
  filter_upwards [ae_of_ae_map hHa hall, hgood] with h h1 h2
  obtain ⟨hEsc, ⟨he0, he⟩, hseg⟩ := h1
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
      (rad_lt (θ := 1 / 2) (by norm_num) m) (rad_lt (by norm_num) m) (hR m) (hTF m) (hon m) hvr hflank.ready haR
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
  obtain ⟨s, hs, hsb, hsoff⟩ := reach_bank hp hρ (rad_mono one_pos) (fun x hx => rad_exists hx)
    he0 he hEsc hfol
  have hsF := arc_off ht hp hl hsb
  have hsc : translate ((v - u : ℝ) : ℂ) (d.run s) ∈ c.trace := by
    rw [hp.2.2.2.2.2.2.2.1] at hsb
    obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1
      (ends_closure hp).2.2 hsb
    exact ⟨τ, ⟨hp.1.trans hτ.1.le, hτ.2.le.trans hp.2.2.1⟩, hτe⟩
  have hrange : c.trace = range c.rep := by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, N17_2Chart.run_coe c t⟩
  have hrun : ∀ t : unitInterval, d.run t = d.rep t := N17_2Chart.run_coe d
  refine ⟨⟨s, hs⟩, ?_, ?_, fun r hr => ?_⟩
  · rw [← hrun, ← hrange]
    exact hsc
  · rw [← hrun]
    exact hsF
  · rw [← hrun, ← hrange]
    exact hsoff r ⟨r.2.1, hr⟩

end IGBlueprint.Lib.N5_2Fin
