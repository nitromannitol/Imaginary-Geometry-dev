import IGBlueprint.Lib.N79_1RulRsdClk
import IGBlueprint.Lib.N79_1RulRsdTrc
import IGBlueprint.Lib.N79_1RulCalRay
import IGBlueprint.Lib.N62_8FinDetRdg

/-!
# Node 79.1, `SidesStep`: the field at a local ray

`wall_of_sees`: if the plane field `G` agrees with the angular field of `h` near the disc of a local ray, and the ray of `G` has the flow line heights at
every time (`Sees`, node 66.1), then `h` has the heights at the local ray (`Wall`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet IGBlueprint.Lib.N79_1RulCal
open IGBlueprint.Lib.N79_1Plane (seen seen_part)
open IGBlueprint.Lib.N79_1Pos (corr)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N62_8Fin (SideChart Banked bankHeight base bv_shrink cap_pts)
open IGBlueprint.Lib.N26_2 (isOpen_halfDisk halfDisk_mono)

theorem turns_lift {R : Curve} {e : Side} {a b r : ℝ} {f : ℂ → ℂ} {S : ℝ → ℝ → ℝ} {T : ℂ → ℂ → ℝ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (closure (halfDisk r))) (hT : Turns R e a b r f S T α) : Lift (halfDisk r) f α := by
  obtain ⟨α', h1, h2⟩ := N27_6Fin.diag_lift (isOpen_halfDisk r) hd (hi.mono subset_closure) (N27_3Fin.pairLift_mono hT.1 subset_closure)
  have h3 : EqOn α α' (halfDisk r) := fun z hz => tendsto_nhds_unique (hT.2.1 z hz) (h2 z hz)
  exact ⟨h1.1.congr h3, fun z hz => by rw [h3 hz]; exact h1.2 z hz⟩

theorem base_sub {r r' : ℝ} (h : r' ≤ r) : base r' ⊆ closure (halfDisk r) := fun _ hz => N27_6Fin.mem_clHalf hz.1 (hz.2.trans_le h)

/-- A half disc read in the angular field is read in the field of the cut. -/
theorem coord_angular (p : PairParameters) {I : AnnularCut} (hI : I.marked) {c : ℂ} {η u : ℝ} (hη : 2 * η < π) (hU : ball c η ⊆ I.openStrip)
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f (halfDisk u)) (hi : InjOn f (halfDisk u)) (hm : MapsTo f (halfDisk u) (ball c η))
    (hα : ContinuousOn α (halfDisk u)) {G : PlaneField} {h : Fld I.window}
    (he : restrictField (win (ball c η)) G = I.angularField p h (win (ball c η))) :
    coordField (hCap u) f α (chi p.q) G = coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * α w - corr p I (f w)) 1 h := by
  have hpt : points (hCap u) = halfDisk u := N27_1Q3.points_hCap _
  have hV : points (win (ball c η)) = ball c η := N79_1.points_disc _ _
  have h1 := N27_1Fin.coord_cut (W := win (ball c η)) (A := hCap u) le_top (g := f) (b := α) (chi p.q) (by rw [hpt]; exact hd)
    (by rw [hpt]; exact hi) (by rw [hpt, hV]; exact hm) (by rw [hpt]; exact hα) G
  rw [← h1, he]
  have h2 := N4_6FieldCompose.pullAdd_comp (U := I.window) (V := win (ball c η)) (W := hCap u) (f := E I) (g := f) (a := corr p I)
    (b := fun z => -chi p.q * α z) ((map_facts hI).1.mono (by rw [hV]; exact hU)) (by rw [hV]; exact inj_disc hI hη hU)
    ((maps_window hI).mono_left (by rw [hV]; exact hU)) ((corr_cont p hI).mono (by rw [hV]; exact hU)) (by rw [hpt]; exact hd)
    (by rw [hpt]; exact hi) (by rw [hpt, hV]; exact hm) (by rw [hpt]; exact continuousOn_const.mul hα) h
  refine h2.trans ?_
  show pullAdd (hCap u) (E I ∘ f) _ h = pullAdd (hCap u) _ _ h
  congr 1
  funext z
  ring

/-- **The field at a local ray.** -/
theorem wall_of_sees {p : PairParameters} (hp : p.good) {I : AnnularCut} (hI : I.marked) {s : Bool} {F : WPField (sd p.q).r → PlaneRay} {G : PlaneField}
    {h : Fld I.window} {c z : ℂ} {δ η T : ℝ} (hδ : δ < η) (hη : 2 * η < π) (hU : ball c η ⊆ I.openStrip) (S : Sees F (AnnularCut.pathAngle p s) z G)
    {i : ℤ} (hi : Turned F (AnnularCut.pathAngle p s) z G i) (he : restrictField (win (ball c η)) G = I.angularField p h (win (ball c η)))
    {R : Curve} (hR : R = seen (ray F (AnnularCut.pathAngle p s) z G) z T) (hin : ∀ t ∈ Icc (0 : ℝ) 1, R.run t ∈ pt '' closedBall c δ) :
    Wall p I s R h := by
  obtain ⟨hL, hB⟩ := S.2 i hi
  set L := lay F (AnnularCut.pathAngle p s) z G i with hLd
  obtain ⟨τ, t1, t2, t3⟩ := seen_part (S.1.ridge z) T le_rfl zero_lt_one le_rfl
  rw [N1_1.part_zero_one, ← hR] at t3
  intro a b ha hab hb hinj
  have hsub : Ioo a b ⊆ Ioc 0 1 := fun t ht => ⟨ha.trans_lt ht.1, ht.2.le.trans hb⟩
  have hv : ∀ t ∈ Ioo a b, value (R.run t) = L.pos (τ t) := fun t ht => by
    rw [(t3 t (hsub ht)).1, hLd, lay_pos S.1]; rfl
  obtain ⟨S₀, hS, hnear⟩ := exists_turn hL hab (t1.mono hsub) (t2.mono hsub) hv hinj
  refine ⟨S₀, hS, fun e r f Θ α hf hT => ?_⟩
  obtain ⟨ρ, c1, c2, c3⟩ := rim_clock hf ((hL.cont.comp_continuousOn (t1.mono hsub)).congr hv) hinj
  have hα := turns_lift hf.2.2.2.1 hf.2.2.1 hT
  obtain ⟨hr, hfc, hfi, hfd, hfm, -, -⟩ := id hf
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  obtain ⟨ε, hε, hεs, hεt⟩ := hnear (ρ 0) (c3 0 h0).1
  -- a smaller half disc
  obtain ⟨r₁, hr₁, k1, k2⟩ : ∃ r₁ ∈ Ioo 0 r, (∀ x ∈ Ioo (-r₁) r₁, ρ x ∈ Ioo (ρ 0 - ε) (ρ 0 + ε)) ∧ MapsTo f (halfDisk r₁) (ball c η) := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ρ x ∈ Ioo (ρ 0 - ε) (ρ 0 + ε) :=
      (c1.continuousAt (Icc_mem_nhds (by linarith) hr)).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨ε₁, hε₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : f ((0 : ℝ) : ℂ) ∈ ball c η := by
      obtain ⟨w, hw, hw'⟩ := hin (ρ 0) (Ioc_subset_Icc_self (hsub (c3 0 h0).1))
      rw [(c3 0 h0).2, ← hw']
      exact closedBall_subset_ball hδ hw
    obtain ⟨ε₂, hε₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((hfc _ (real_mem hr h0)).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds h3))
    obtain ⟨m, hm⟩ : ∃ m, m = min (min ε₁ ε₂) r / 2 := ⟨_, rfl⟩
    have h5 : 0 < min (min ε₁ ε₂) r := lt_min (lt_min hε₁ hε₂) hr
    have h6 : min (min ε₁ ε₂) r ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have h7 : min (min ε₁ ε₂) r ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have h8 : min (min ε₁ ε₂) r ≤ r := min_le_right _ _
    refine ⟨m, ⟨by linarith, by linarith⟩, fun x hx => h2 x ?_, fun w hw => h4 ⟨?_, subset_closure (halfDisk_mono (by linarith) hw)⟩⟩
    · rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [Complex.ofReal_zero]; exact ball_subset_ball (by linarith) hw.2
  have hI1 : ∀ x ∈ Ioo (-r₁) r₁, x ∈ Icc (-r) r := fun x hx => ⟨by linarith [hx.1, hr₁.2], by linarith [hx.2, hr₁.2]⟩
  have hsub1 := halfDisk_mono hr₁.2.le
  have hbs := base_sub hr₁.2.le
  have hmo : ∀ x ∈ Ioo (-r₁) r₁, ∀ y ∈ Ioo (-r₁) r₁, x < y → e.opp.sign * ρ x < e.opp.sign * ρ y := fun x hx y hy hxy => c2 (hI1 x hx) (hI1 y hy) hxy
  have SC : SideChart L e (τ (ρ 0)) r₁ f Θ α fun x => τ (ρ x) := by
    refine ⟨hr₁.1, hfc.mono hbs, hfi.mono hbs, hfd.mono hsub1, N27_3Fin.pairLift_mono hT.1 hbs, fun w hw => hT.2.1 w (hsub1 hw), rfl,
      t1.comp (c1.mono hI1) fun x hx => hsub (c3 x (hI1 x hx)).1, fun x hx y hy hxy => ?_, fun x hx => ⟨by rw [hL.all]; trivial, ?_⟩⟩
    · have h1 := hmo x hx y hy hxy
      have h2 := hsub (c3 x (hI1 x hx)).1
      have h3 := hsub (c3 y (hI1 y hy)).1
      cases e
      · have h4 : (1 : ℝ) * ρ x < 1 * ρ y := h1
        have h5 := t2 h2 h3 (by linarith)
        show (1 : ℝ) * τ (ρ x) < 1 * τ (ρ y)
        linarith
      · have h4 : (-1 : ℝ) * ρ x < -1 * ρ y := h1
        have h5 := t2 h3 h2 (by linarith)
        show (-1 : ℝ) * τ (ρ x) < -1 * τ (ρ y)
        linarith
    · rw [(c3 x (hI1 x hx)).2]; exact hv _ (c3 x (hI1 x hx)).1
  obtain ⟨r', hr', h5⟩ := (hB (τ (ρ 0))).1 e r₁ f Θ α _ SC fun _ _ => trivial
  have x0 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], hr'.1⟩
  have y0 : r' / 2 ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], by linarith [hr'.1]⟩
  have h6 := h5 0 x0 (r' / 2) y0 (by linarith [hr'.1])
  have hI2 : ∀ x ∈ Ioo (-r') r', x ∈ Ioo (-r₁) r₁ := fun x hx => ⟨by linarith [hx.1, hr'.2], by linarith [hx.2, hr'.2]⟩
  -- the height
  have hχ : AnnularCut.pathAngle p s * chi p.q = if s then p.d else 0 := by
    have hσ' : chi p.q ≠ 0 := (chi_pos' (show flowing p.q from hp.1)).ne'
    unfold AnnularCut.pathAngle
    split_ifs
    · field_simp
    · ring
  have hoff : L.offset = -(if s then p.d else 0) := by
    show -AnnularCut.pathAngle p s * chi p.q - ((0 : ℤ) : ℝ) * (sd p.q).r = _
    rw [neg_mul, hχ]; push_cast; ring
  have hlev : bankHeight p.q L e Θ (fun x => τ (ρ x)) 0 (r' / 2) = Rai.level p s e := by
    set y := r' / 2 with hy
    have a1 := hI1 0 (hI2 0 x0)
    have a2 := hI1 y (hI2 y y0)
    have b1 := c3 0 a1
    have b2 := c3 y a2
    have d1 := hmo 0 (hI2 0 x0) y (hI2 y y0) (by linarith [hr'.1])
    have hz : (((0 : ℝ) : ℂ)) ≠ ((y : ℝ) : ℂ) := fun h => by
      have : (0 : ℝ) = y := by exact_mod_cast h
      linarith [hr'.1]
    have hsym := (hT.1.2 _ (real_mem hr a1) _ (real_mem hr a2) hz).2
    unfold bankHeight
    rw [hoff]
    cases e
    · have h7 : (1 : ℝ) * ρ 0 < 1 * ρ y := d1
      have h8 : ρ 0 < ρ y := by linarith
      have h9 := t2 (hsub b1.1) (hsub b2.1) h8
      have h10 : S₀ (ρ 0) (ρ y) = Θ ((0 : ℝ) : ℂ) ((y : ℝ) : ℂ) + 0 := hT.2.2 0 a1 y a2 _ b1.1 _ b2.1 b1.2 b2.2 h8
      rw [min_eq_left h9.le, max_eq_right h9.le, ← hεt _ (k1 0 (hI2 0 x0)) _ (k1 y (hI2 y y0)) h8, h10]
      show (-1 : ℝ) * lam p.q + _ + chi p.q * (_ - _ - 0) = -lam p.q - _
      ring
    · have h7 : (-1 : ℝ) * ρ 0 < -1 * ρ y := d1
      have h8 : ρ y < ρ 0 := by linarith
      have h9 := t2 (hsub b2.1) (hsub b1.1) h8
      have h10 : S₀ (ρ y) (ρ 0) = Θ ((y : ℝ) : ℂ) ((0 : ℝ) : ℂ) + π := hT.2.2 y a2 0 a1 _ b2.1 _ b1.1 b2.2 b1.2 h8
      rw [min_eq_right h9.le, max_eq_left h9.le, ← hεt _ (k1 y (hI2 y y0)) _ (k1 0 (hI2 0 x0)) h8, h10, ← hsym]
      show (1 : ℝ) * lam p.q + _ + chi p.q * (_ - _ - π) = lam p.q - _
      ring
  rw [hlev] at h6
  have hsub2 := (halfDisk_mono hr'.2).trans hsub1
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr₁.2.le⟩, fun u hu => tr_of_bv hu.1 ?_⟩
  have h7 := bv_shrink (U := (⊤ : Window)) hu.2.le (hfd.mono hsub2) ((hfi.mono subset_closure).mono hsub2) (fun _ _ => mem_univ _) (hα.1.mono hsub2) h6
  have hsub3 := (halfDisk_mono hu.2.le).trans hsub2
  rwa [coord_angular p hI hη hU (hfd.mono hsub3) ((hfi.mono subset_closure).mono hsub3)
    (k2.mono_left (halfDisk_mono (hu.2.le.trans hr'.2))) (hα.1.mono hsub3) he] at h7

end IGBlueprint.Lib.N79_1Rul.Rsd
