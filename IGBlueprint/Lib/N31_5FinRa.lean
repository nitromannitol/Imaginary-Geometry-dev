import IGBlueprint.Lib.N31_5FinRaDs
import IGBlueprint.Lib.N27_1Q10Disc

/-!
# Node 31.5, step `ReadAll`: every ordinary ray is readable

`readable_transfer`: a time before the exit from a window `V` can be read from another ray with the same ray stopped at the
exit from `V` and the same field in a neighbourhood `O` of `V`. `same_outcome`: almost every outcome has such a
readable ray over the zero boundary field of a large disc. `readAll : ReadAll`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine Std raysOf measurable_raysOf)
open IGBlueprint.Lib.N27_3K8 (Ob Agree agree_of_stop logPath_stop exists_windows exists_window code_ac exists_same)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)
open IGBlueprint.Lib.N22_1Fin (Good RayPath rayCode rayDecode_rayCode)
open IGBlueprint.Lib.N27_1Fin (Bank Reads)
open IGBlueprint.Lib.N27_5FinHR (Val)

/-! ### Two rays with the same stopped ray -/

theorem reads_agree {p : Seed} {U U' V : Window} {z : ℂ} {g g' : Ray} {e : PlaneRay} {q : ℝ}
    (h : Rg p (around U z) g) (h' : Rg p (around U' z) g') (hf : Fine (around U z) g) (h0 : (0 : ℂ) ∈ points V)
    (hV : insideCompactly V (around U z)) (hV' : insideCompactly V (around U' z))
    (he : Ray.stop (around U' z) V g' = Ray.stop (around U z) V g)
    (hq : q < (Ray.stop (around U z) V g).exitTime V) (hl : Ray.live (around U z) g q) (hR : Reads U' z g' e q) :
    Reads U z g e q := by
  refine ⟨hf, hl, fun t ht => ?_⟩
  rw [← hR.log t ht, logPath_stop h h0 hV (ht.trans hq.le), logPath_stop h' h0 hV' (by
    rw [he]; exact ht.trans hq.le), he]

/-- A ray is in the window before the exit. -/
theorem pos_before {p : Seed} {U V : Window} {z : ℂ} {g : Ray} (h : Rg p (around U z) g) (hf : Fine (around U z) g)
    (h0 : (0 : ℂ) ∈ points V) (hV : insideCompactly V (around U z)) {k θ s : ℝ}
    (hs : s < (Ray.stop (around U z) V g).exitTime V) (hl : Ray.live (around U z) g s) :
    ∃ w ∈ points V, (Passage.ray U z g k θ).pos s = w + z := by
  refine ⟨_, (h.adm_stop h0 hV).1.2.1 s hs, ?_⟩
  have h1 : (Passage.ray U z g k θ).pos s = N25_6Fin.posAt (around U z) g s + z := hf.pos_eq hl
  rw [h1]
  congr 1
  show (Ray.atClock (around U z) g s).η s = _
  rw [N27_3K8.clock_stop h h0 hV hs.le]
  show (Ray.stop (around U z) V g).η (min s s) = _
  rw [min_self]

/-- **The heights are read from the other ray.** -/
theorem readable_transfer {p : Seed} {k θ : ℝ} {U U' V O : Window} {z : ℂ} {g g' : Ray} {h : Fld U} {h' : Fld U'}
    (hr : Rg p (around U z) g) (hr' : Rg p (around U' z) g') (hf : Fine (around U z) g) (h0 : (0 : ℂ) ∈ points V)
    (hVO : insideCompactly V (around O z)) (hO : O ≤ U) (hO' : O ≤ U')
    (hV : insideCompactly V (around U z)) (hV' : insideCompactly V (around U' z))
    (he : Ray.stop (around U' z) V g' = Ray.stop (around U z) V g) (hh : restrictField O h' = restrictField O h)
    (hread : Readable k U' z θ h' g') (q : ℚ) (hq : (q : ℝ) < (Ray.stop (around U z) V g).exitTime V)
    (hl : Ray.live (around U z) g q) :
    ∃ e : PlaneRay, N29_7Fin.Fine e ∧ Reads U z g e q ∧
      let a := Passage.ray U z g k θ
      ∀ s < (q : ℝ), a.isolatedIn (a.I ∩ Iic (q : ℝ)) s → ∀ F : Flattening, F.straight a s → ∀ d : Side,
        ∃ (r : ℝ) (φ : ℂ → ℂ) (A : ℂ → ℂ → ℝ) (T : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ball (a.pos s) ε ⊆ points U ∧
          Bank d e ((Homeomorph.addRight z).trans F.F) (fun v w => F.L (v + z) (w + z)) q s r φ A T ∧
          Heights k z θ h (a.earlier q) d r φ A (ball (a.pos s) ε) := by
  have A := agree_of_stop hr hr' hf hread.1 h0 hV hV' he k θ
  have hl' : Ray.live (around U' z) g' q := A.lowb _ A.hb hq.le
  obtain ⟨e, hE, hR', hall⟩ := hread.2 q hl'
  have hR := reads_agree hr hr' hf h0 hV hV' he hq hl hR'
  refine ⟨e, hE, hR, ?_⟩
  intro a s hs hiso F hF d
  have hsτ := hs.trans hq
  have hpos : a.pos s = (Passage.ray U' z g' k θ).pos s := A.pos s hsτ.le
  have hea : a.earlier q = (Passage.ray U' z g' k θ).earlier q := by
    rw [hR.earlier hE le_rfl, hR'.earlier hE le_rfl]
  obtain ⟨r, φ, A', T, ε, hε, hεU, hB, hH⟩ := hall s hs (A.isolated hq.le hiso) F ((A.twin hsτ).straight hF) d
  have hpO : a.pos s ∈ points O := by
    obtain ⟨w, hw, hwe⟩ := pos_before (k := k) (θ := θ) hr hf h0 hV hsτ (N28_2Fin.low_alive hl hs.le)
    show (Passage.ray U z g k θ).pos s ∈ points O
    rw [hwe]
    exact mem_around.1 (hVO.2 (subset_closure hw))
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 O.isOpen _ hpO
  refine ⟨r, φ, A', T, min ε ε₁, lt_min hε hε₁, fun w hw => hO (hb₁ (ball_subset_ball (min_le_right _ _) hw)),
    hB, ?_⟩
  intro c w ρ β hsub f hf' G δ x hδ hG hG0 hGm hfG τ hτ hτG
  rw [hea] at hf'
  have h1 := hH c w ρ β (hsub.trans (by rw [← hpos]; exact ball_subset_ball (min_le_left _ _))) f hf' G δ x hδ hG hG0
    hGm hfG τ hτ hτG
  have hfO : MapsTo f H (points O) := fun u hu =>
    hb₁ (ball_subset_ball (min_le_right _ _) (hsub (hf'.maps_ball hu).1))
  rw [← N27_1Fin.coord_cut (A := hWin) hO' (chi k) hf'.diff hf'.inj hfO hτ.1 h', hh,
    N27_1Fin.coord_cut (A := hWin) hO (chi k) hf'.diff hf'.inj hfO hτ.1 h] at h1
  exact h1

/-! ### An outcome over a disc -/

section Sample

variable {p : Seed} {b : Background} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {θ : ℝ}
  {h h' : Ω → Fld b.U} {γ : Ω → Ray}

/-- A sample with another version of the field. -/
theorem samp_congr (hs : RaySample b p P z θ h γ) (hF : h =ᵐ[P] h') : RaySample b p P z θ h' γ := by
  obtain ⟨hz, hγ, hs⟩ := hs
  refine ⟨hz, hγ, ?_⟩
  by_cases hU : b.U = ⊤
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    refine (ite_eq_left hU).symm ▸ (?_ : ∃ e : Ω → PlaneRay, _)
    refine ⟨e, ⟨he.1.congr (hF.mono fun x hx => ?_), ?_⟩, ?_⟩
    · show (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))) = _
      rw [hx]
    · rw [← he.2]
      refine Measure.map_congr (hF.mono fun x hx => ?_)
      show (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h' x))) = _
      rw [← hx]
    · filter_upwards [hal, hF] with x h7 hx
      rw [← hx]; exact h7
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    refine (ite_eq_right hU).symm ▸ (?_ : HasLawOn P _ _)
    refine ⟨hs'.1.congr (hF.mono fun x hx => ?_), ?_⟩
    · show (γ x, moveField (around b.U z) z (θ * p.σ) (h x)) = _
      rw [hx]
    · rw [← hs'.2]
      refine Measure.map_congr (hF.mono fun x hx => ?_)
      show (γ x, moveField (around b.U z) z (θ * p.σ) (h' x)) = _
      rw [← hx]

/-- The code of the stopped ray as a random variable. -/
theorem exists_code [IsProbabilityMeasure P] (hp : p.good) (hb : b.fits p) (hl : HasLawOn P h b.law)
    (hs : RaySample b p P z θ h γ) {V O : Window} (hO : Ob b z V O) :
    ∃ C : Ω → RayPath, Measurable C ∧ (∀ᵐ x ∂P, C x = rayCode (Ray.stop (around b.U z) V (γ x))) ∧
      ∀ᵐ x ∂P, Ray.stop (around b.U z) V (γ x) ∈ Good := by
  obtain ⟨Φ, hΦ, h1, h2, -⟩ := N27_1Q10.exists_reading hp hb hl hs hO
  refine ⟨fun x => Φ (hs.2.1.mk γ x), hΦ.comp hs.2.1.measurable_mk, ?_, h2⟩
  filter_upwards [h1, hs.2.1.ae_eq_mk] with x x1 x2
  rw [← x1, ← x2]

/-- **Almost every outcome has the same stopped ray and the same field near it as a readable ray over a disc.** -/
theorem same_outcome [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) (hb : b.fits (.flow k 0 0))
    (hl : HasLawOn P h b.law) (hs : RaySample b (.flow k 0 0) P z θ h γ) {V : Window} (v0 : (0 : ℂ) ∈ points V)
    (vc : IsConnected (points V)) (vK : IsCompact (closure (points V)))
    (vU : ∀ w ∈ closure (points V), w + z ∈ points b.U) :
    ∃ O W : Window, Ob b z V O ∧ Ob (.proper W 0) z V O ∧ ∀ᵐ x ∂P, ∃ (h' : Fld W) (γ' : Ray),
      Readable k W z θ h' γ' ∧ Rg (.flow k 0 0) (around W z) γ' ∧ restrictField O h' = restrictField O (h x) ∧
        Ray.stop (around W z) V γ' = Ray.stop (around b.U z) V (γ x) := by
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  obtain ⟨O, R, hR0, hO, hO'⟩ := exists_windows (b := b) (z := fun _ => z) (V := fun _ => V)
    (fun _ => v0) (fun _ => vc) (fun _ => vK) (fun _ => vU)
  replace hO := hO 0
  replace hO' := hO' 0
  obtain ⟨hW1, hW2, hW3⟩ := N28_2Fin.disc_facts (q := 0) hR0
  have hdom := N27_3K13.dom_ball (q := 0) hR0
  set W := ballWin 0 R with hWd
  refine ⟨O, W, hO, hO', ?_⟩
  obtain ⟨Λ, hΛ, -⟩ : ∃ Λ : Measure (Std W),
      OrdinaryFamily (.proper W 0) k Λ (fun _ : ℕ => z) (fun _ => θ) Prod.fst raysOf ∧ True := by
    obtain ⟨Λ, hΛ, -⟩ := N27_5Fin.exists_family hk hW1 hW2 hW3 (fun _ => z) (fun _ => hO'.le hO'.mem) fun _ => θ
    exact ⟨Λ, hΛ, trivial⟩
  have hΛp : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hne : Nonempty (Std W) := Measure.nonempty_of_neZero Λ
  have hF0 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs' : RaySample (.proper W 0) (.flow k 0 0) Λ z θ Prod.fst fun s => raysOf s 0 := hΛ.2.2.2.2.1 0
  -- a measurable version of the field
  have hhe : h =ᵐ[P] hl.1.mk h := hl.1.ae_eq_mk
  have hs₁ := samp_congr hs hhe
  have hl₁ : HasLawOn P (hl.1.mk h) b.law := ⟨hl.1.measurable_mk.aemeasurable, (Measure.map_congr hhe).symm.trans hl.2⟩
  obtain ⟨C, hC, hC1, hC2⟩ := exists_code hp hb hl₁ hs₁ hO
  obtain ⟨C', hC', hC1', hC2'⟩ := exists_code hp hΛ.2.1 hΛ.2.2.2.1 hs' hO'
  have hac := code_ac hp hb hW1 hW2 hW3 hl.1.measurable_mk measurable_fst hs₁ hs' hO hO' hC hC' hC1 hC1'
  have hm : Measurable fun x => (restrictField O (hl.1.mk h x), C x) :=
    ((N25_2.measurable_restrictField hO.le).comp hl.1.measurable_mk).prodMk hC
  have hm' : Measurable fun s : Std W => (restrictField O s.1, C' s) :=
    ((N25_2.measurable_restrictField hO'.le).comp measurable_fst).prodMk hC'
  have h1 := exists_same hm.aemeasurable hm' hac
    ((readable_disc hk hdom measurable_fst.aemeasurable hs').and
      ((N27_1Q10.ae_rg1 (b := .proper W 0) hp hΛ.2.1 hs').and (hC1'.and hC2')))
  filter_upwards [h1, hhe, hC1, hC2] with x ⟨s, ⟨s1, s2, s3, s4⟩, s5⟩ x1 x2 x3
  refine ⟨s.1, raysOf s 0, s1, s2, ?_, ?_⟩
  · rw [x1]; exact congrArg Prod.fst s5
  · have h6 : C' s = C x := congrArg Prod.snd s5
    rw [s3, x2] at h6
    exact (rayDecode_rayCode s4).symm.trans ((congrArg _ h6).trans (rayDecode_rayCode x3))

end Sample

/-- **Every ordinary ray is readable.** -/
theorem readAll : ReadAll := by
  intro Ω _ P _ k θ hk b z h γ ⟨hb, hl, hs⟩
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hr := N27_1Q10.ae_rg1 hp hb hs
  have hfine : ∀ᵐ x ∂P, Fine (around b.U z) (γ x) := N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hb hs
  obtain ⟨V, hV⟩ := N25_1Fin.exists_wins hs.1
  choose O W hO hO' hsame using fun n => same_outcome hk hb hl hs (hV.zero n) (hV.conn n) (hV.cpt n) (hV.sub n)
  filter_upwards [hr, hfine, ae_all_iff.2 hsame] with x h1 h2 h3
  refine ⟨h2, fun q hq => ?_⟩
  obtain ⟨n, hn⟩ := exists_window h1 h2 hV hq
  obtain ⟨h', γ', a1, a2, a3, a4⟩ := h3 n
  exact readable_transfer h1 a2 h2 (hV.zero n) (hO n).inO (hO n).le (hO' n).le (hO n).exit.2.2 (hO' n).exit.2.2 a4 a3 a1
    q hn hq

end IGBlueprint.Lib.N31_5Fin
