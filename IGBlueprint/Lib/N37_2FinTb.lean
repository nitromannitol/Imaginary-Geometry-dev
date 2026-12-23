import IGBlueprint.Lib.N37_2FinTa

/-!
# Node 37.2: the next piece at a record stop of the plane ray, off the mark

By node 24.1 the conditional law at a record stop, seen in the cap of an opening, is equivalent to the chordal pair of the word of
the opening. If the mark is far, `cho_field` replaces the word by the one without forces. `planeCn`: so the plane ray and its field
have the property `Cn` at every record stop. The passage from the conditional laws to the joint law is that of `N30_4FinOwG`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N30_4Fin N30_4FinSMe PlaneTurn RMk N30_4FinOwG
open IGBlueprint.Lib.N24_1Fin (ChartOK chartOK_of quotient_reduce k0 geo_of_valid measurable_anchored Surv)

/-- A far mark leaves the word clear near the opening. -/
theorem clear_far {w v ρ : ℝ} {R x : ℝ} (hl : (before w v ρ (Zz w v) R x).word.legal) (h : Fs w v ρ R) :
    N27_1Fin.Clear (before w v ρ (Zz w v) R x).word (4 * R) := by
  set o := before w v ρ (Zz w v) R x with ho
  have hloc : ∀ i : o.a.Idx, o.location i = Lo w v ρ := fun i => by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi; rfl
  have hmem : ∀ (P : o.a.Idx → Prop) [DecidablePred P] (l : List o.a.Idx) (m : ℝ × ℝ),
      m ∈ (l.filter fun i => P i).map (fun i => (o.location i, o.a.ρ i)) → m.1 = Lo w v ρ := by
    intro P _ l m hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
    exact hloc i
  obtain ⟨-, h1, -, h2⟩ := hl.1
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h3 : o.word.xL i = Lo w v ρ := hmem _ _ _ (List.get_mem o.word.left i)
    have h4 := h1 i
    rw [h3] at h4 ⊢
    have h5 : 4 * R ≤ |Lo w v ρ| := h
    rw [abs_of_nonpos h4] at h5; linarith
  · have h3 : o.word.xR i = Lo w v ρ := hmem _ _ _ (List.get_mem o.word.right i)
    have h4 := h2 i
    rw [h3] at h4 ⊢
    have h5 : 4 * R ≤ |Lo w v ρ| := h
    rwa [abs_of_nonneg h4] at h5

/-- The property for the recharted field. -/
def Ob (p : Seed) (w v : ℝ) (z : ℂ) (R x : ℝ) (K : ModField punctured p.r) (r : Radial) : Prop :=
  ∀ a : Fld (hCap (2*R)), reduceField p.r a = (before w v p.ρ z R x).quotient p K → (before w v p.ρ z R x).reads p.q a →
    (before w v p.ρ z R x).cut r = capGraph p.q (.bare, R, ⟨hCap (2*R), a⟩) ∧ Nice (2 * R) (cen p.q (2 * R) a)

/-- **One record.** -/
theorem fibre_far {p : Seed} (hG : CapVersion p.q (capGraph p.q)) (hp : p.good) (hq : 0 < p.q) {w v : ℝ} {R x : ℝ}
    (hF : Fs w v p.ρ R) (hv : (before w v p.ρ (Zz w v) R x).valid) {J : Measure (Radial × ModField punctured p.r)}
    (hcut : AEMeasurable (fun y : Radial × ModField punctured p.r => (before w v p.ρ (Zz w v) R x).cut y.1) J)
    (hJ : (before w v p.ρ (Zz w v) R x).planeGraph p J) : ∀ᵐ y ∂J, Ob p w v (Zz w v) R x y.2 y.1 := by
  have hl : (before w v p.ρ (Zz w v) R x).word.legal := op_legal hp hv
  have hcl := clear_far hl hF
  set o := before w v p.ρ (Zz w v) R x with ho
  obtain ⟨-, h1, ⟨⟨h2, h3⟩, -⟩⟩ := hJ
  have hR : 0 < R := hv.2.1
  have hrm : Measurable (restrictField (hCap (2 * o.R)) : HField → Fld (hCap (2 * o.R))) :=
    N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
  have hTm : Measurable fun x : Curve × HField => (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2) :=
    ((N37_3.measurable_through (N24_1Fin.isClosed_outer o.R)).comp measurable_fst).prodMk (hrm.comp measurable_snd)
  have hΦ : AEMeasurable (fun x : Radial × ModField punctured p.r => (o.cut x.1, o.anchored p x.2)) J :=
    hcut.prodMk ((measurable_anchored (chartOK_of p hv rfl) (N21_2.seed_r_pos hp)).comp measurable_snd).aemeasurable
  have hm : MeasurableSet {y : Curve × Fld (hCap (2 * o.R)) | y.1 = capGraph p.q (.bare, o.R, ⟨hCap (2 * o.R), y.2⟩) ∧
      Nice (2 * o.R) (cen p.q (2 * o.R) y.2)} :=
    (measurableSet_eq_fun measurable_fst (hG.1.comp (measurable_const.prodMk (measurable_const.prodMk
      ((N5_3Fin.measurable_mkPatch (hCap (2 * o.R))).comp measurable_snd))))).inter
      (((measurable_cen p.q (2 * o.R)).comp measurable_snd) (measurableSet_nice _))
  have h4 : ∀ᵐ y ∂o.reference p.q, y.1 = capGraph p.q (.bare, o.R, ⟨hCap (2 * o.R), y.2⟩) ∧
      Nice (2 * o.R) (cen p.q (2 * o.R) y.2) := by
    refine (ae_map_iff hTm.aemeasurable hm).2 ?_
    filter_upwards [hG.2 o.word hl o.R hR, cho_field hq hG hl hR (by linarith : 3 * R < 4 * R) hcl] with y a1 a2
    exact ⟨a1.symm.trans a2.1, a2.2⟩
  filter_upwards [h1, ae_of_ae_map hΦ (h2.ae_le h4)] with y ⟨_, k, hk, hku⟩ h6 a ha har
  have h7 : o.anchored p y.2 = a :=
    (hku _ (Classical.epsilon_spec (p := fun k => reduceField p.r k = o.quotient p y.2 ∧ o.reads p.q k) ⟨k, hk⟩)).trans
      (hku _ ⟨ha, har⟩).symm
  rw [← h7]
  exact h6

/-- The property read from the word at the tip. -/
def Ra (p : Seed) (R : ℝ) (a : CircleWord) (y : Radial × ModField punctured p.r) : Prop :=
  Fs a.w (headV a) p.ρ R →
    Ob p a.w (headV a) (Zz a.w (headV a)) R (Xx a.w (headV a) p.ρ R) y.2 y.1

theorem measurableSet_fs (ρ R : ℝ) : MeasurableSet {x : ℝ × ℝ | Fs x.1 x.2 ρ R} :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_lo ρ))

theorem ra_iff {p : Seed} {e : PlaneRay} {s R : ℝ} (hp : p.good) (hr0 : 0 < p.r) (hr : Rr e s) (hR : 0 < R) (hR' : 8 * R < 1)
    (g : WPField p.r) :
    Ra p R (e.initial p.ρ s) (e.inward s, e.rechart p s g) ↔ (Fs (-e.U s) (-e.V s) p.ρ R → Cq p e g.rep s R) := by
  set n : ℤ := -turn (e.U s) with hn
  set e' := e.addIndex n with he'
  have hU : e.w s = -e'.U s := by
    show -fracTurn (e.U s) = -(e.U s + (n : ℝ) * fullTurn)
    have h1 := turn_spec (e.U s)
    rw [hn]; push_cast; linarith
  have hV : e.v s = -e'.V s := by
    show e.w s - e.X s = -(e'.U s + e.X s)
    rw [hU]; ring
  have hcis := cis_turn e s n
  have hr' : Rr e' s := rr_turn hr n
  show (Fs (e.w s) (e.v s) p.ρ R → Ob p (e.w s) (e.v s) (Zz (e.w s) (e.v s)) R (Xx (e.w s) (e.v s) p.ρ R)
    (e.rechart p s g) (e.inward s)) ↔ _
  rw [hU, hV, fs_cis hcis.1 hcis.2]
  refine imp_congr_right fun hF => ?_
  rw [← cq_turn hp hr hR hR' (hF.fr hR) maps_top n, ← tz_Zz, ← tx_Xx]
  have hv := (valid_far hp hr'.X_mem hR hR' (((fs_cis hcis.1 hcis.2).2 hF).fr hR)).1
  have h2 : (before (-e'.U s) (-e'.V s) p.ρ (tz e' s) R (tx e' p s R)).quotient p (e.rechart p s g) =
      reduceField p.r (e'.capField p s R 0 0 g.rep) := quotient_rechart hr' hv hr0 g
  unfold Ob Cq Oa
  rw [h2, N26_1Fin.inward_addIndex]

/-- **The continuation at a record stop of the plane ray, off the mark.** -/
theorem planeCn {p : Seed} (hG : CapVersion p.q (capGraph p.q)) (hp : p.good) {τ : PlaneRay → ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) : ∀ᵐ x ∂entrance p, ∀ k : PlaneField, reduceField p.r k = x.2 → Cn p x.1 k (τ x.1) := by
  have hq : 0 < p.q := hp.1
  have hr0 : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨hcp, hpre, -, L, hL, hGiv⟩ := N24_1Fin.isEntrance_entrance hp hq
  have hprob : IsProbabilityMeasure (entrance p) := hpre.1
  have hK := hGiv τ (by rw [hcp.1]; exact hτ)
  have hadm : ∀ᵐ x ∂entrance p, x.1.admissible := hpre.2.2.1
  have hgood : ∀ᵐ x ∂entrance p, x.1 ∈ Good := hadm.mono fun x hx =>
    have h := N21_3Fin.admissible_cont hx
    ⟨h.1.1, h.1.2, h.2⟩
  have hStd : StdAe (entrance p) := stdAe_plane hp hgood
  have hrec : ∀ᵐ x ∂entrance p, x.1.record p.ρ (τ x.1) ∈ N20_0.legalPlaneRecord p.ρ :=
    hadm.mono fun x hx => N20_0.record_legalPlaneRecord (fun T => (hx.2 T).1) _ _
  have hτm : AEMeasurable (fun x : PlanePair p => τ x.1) (entrance p) := by
    have h1 := hτ.1
    rw [← hcp.1] at h1
    exact h1.comp_aemeasurable measurable_fst.aemeasurable
  -- the angles at the stop
  have hang : AEMeasurable (fun x : PlanePair p => (-x.1.U (τ x.1), -x.1.V (τ x.1))) (entrance p) := by
    have hm := N20_0.measurable_planeEval (R := fun x : PlanePair p => N20_0.planeContinuous x.1)
      (N20_0.measurable_planeContinuous.comp measurable_fst)
      (fun x => by
        unfold N20_0.planeContinuous
        split_ifs with h
        · exact h
        · exact ⟨⟨continuous_const, continuous_const⟩, continuous_const⟩) hτm.measurable_mk
    refine ⟨_, hm.1.neg.prodMk (hm.1.add hm.2.1).neg, ?_⟩
    filter_upwards [hadm, hτm.ae_eq_mk] with x h1 h2
    have h3 : N20_0.planeContinuous x.1 = x.1 := ite_eq_left (N21_3Fin.admissible_cont h1)
    simp only [Pi.neg_apply, Pi.add_apply, h3, ← h2]
    rfl
  have hrep : AEMeasurable (fun x : PlanePair p => (x.1, x.2.rep, τ x.1)) (entrance p) :=
    measurable_fst.aemeasurable.prodMk (((N21_2Fin.measurable_rep hr0).comp measurable_snd).aemeasurable.prodMk hτm)
  -- one radius
  have key : ∀ j : ℕ, 8 * rad j < 1 → ∀ᵐ x ∂entrance p,
      Fs (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) → Cq p x.1 x.2.rep (τ x.1) (rad j) := fun j hj => by
    have hR := rad_pos j
    have hne : Nonempty (Radial × ModField punctured p.r) := ⟨default, reduceField p.r 0⟩
    obtain ⟨S, hS, hSe⟩ := exists_cq (p := p) hG.1 ⊤ hR hj
    have hiff : ∀ᵐ x ∂entrance p, Ra p (rad j) (x.1.record p.ρ (τ x.1)).2.2 (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2) ↔
        (Fs (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) → Cq p x.1 x.2.rep (τ x.1) (rad j)) := by
      filter_upwards [hadm] with x hx
      exact ra_iff hp hr0 (rr_of hx _) hR hj x.2
    have hfib := ae_of_fibres (Q := Ra p (rad j)) hStd hK (g := fun z : N20_0.PlaneRecord => z.2.2)
      (measurable_snd.comp measurable_snd) ?_ ?_ ?_
    · filter_upwards [hfib, hiff] with x h1 h2 using h2.1 h1
    · refine ((std_word p.ρ).prod (std_radial.prod (std_mod N24_1Fin.punctured_nonempty hr0))).stdAe ?_
      refine (ae_map_iff (((measurable_snd.comp measurable_snd).comp_aemeasurable hK.1).prodMk hK.2.1)
        ((N20_0.measurableSet_reciprocalSet p.ρ).prod (N21_3.measurableSet_Cset.prod MeasurableSet.univ))).2 ?_
      filter_upwards [hrec, hadm] with x h1 h2
      exact ⟨h1.1, inward_cset (rr_of h2 _), trivial⟩
    · have h1 : NullMeasurableSet {x : PlanePair p | Fs (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) →
          (x.1, x.2.rep, τ x.1) ∈ S} (entrance p) :=
        ((hang.nullMeasurable (measurableSet_fs p.ρ (rad j))).compl.union (hrep.nullMeasurable hS)).congr
          (Eventually.of_forall fun x => propext imp_iff_not_or.symm)
      refine h1.congr ?_
      filter_upwards [hiff, hadm] with x h2 h3
      refine propext (Iff.trans ?_ h2.symm)
      exact imp_congr_right fun hF => hSe _ _ _ (rr_of h3 _) maps_top (hF.fr hR)
    · refine ((ae_map_iff hK.1 (N20_0.measurableSet_legalPlaneRecord p.ρ)).2 hrec).mono fun z hz => ?_
      by_cases hF : Fs z.2.2.w (headV z.2.2) p.ρ (rad j)
      swap
      · exact Eventually.of_forall fun y h => absurd h hF
      have ha := N20_0.eq_reciprocal_of_mem hz.1
      set w := z.2.2.w
      set v := headV z.2.2
      let e₀ : PlaneRay := ⟨fun _ => -w, fun _ => w - v, fun _ => 0⟩
      have hU : -e₀.U 0 = w := neg_neg w
      have hV : -e₀.V 0 = v := by show -(-w + (w - v)) = v; ring
      have hX : e₀.X 0 ∈ Icc 0 fullTurn := by
        have h1 : v + 2 * π - w ∈ Icc 0 (2 * π) := hz.2
        show w - v ∈ Icc 0 (2 * π)
        exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
      have hvu := valid_far (e := e₀) (s := 0) hp hX hR hj (by rw [hU, hV]; exact Fs.fr hR hF)
      rw [tipChart_eq, tz_Zz, tx_Xx, hU, hV] at hvu
      obtain ⟨hv, hu⟩ := hvu
      have hSv : N24_1Fin.Surv (N24_1Fin.geo_of_valid hv) p.q p.b p.C (L z.2.2) := by
        have h1 := N24_1Fin.surv_of_kernels hq (N24_1Fin.geo_of_valid hv) hv.1 hL
        rw [ha]; exact h1
      refine (fibre_far hG hp hq hF hv (cut_aem hq hv hSv) (N24_1Fin.planeGraph_of_surv hp hq hv hu rfl hSv)).mono fun y hy _ => hy
  have hall : ∀ᵐ x ∂entrance p, ∀ j : ℕ, 8 * rad j < 1 →
      Fs (-x.1.U (τ x.1)) (-x.1.V (τ x.1)) p.ρ (rad j) → Cq p x.1 x.2.rep (τ x.1) (rad j) :=
    ae_all_iff.2 fun j => by
      by_cases hj : 8 * rad j < 1
      · exact (key j hj).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h => absurd h hj
  filter_upwards [hall, hadm] with x h1 h2 k hk
  have hr := rr_of h2 (τ x.1)
  filter_upwards [ev_eight] with j h3 h4
  refine (oa_red (red_cap hr.tip.1 (rad_pos j) h3 maps_top ?_)).1 (h1 j h3 h4)
  rw [hk]
  exact (N25_2Pin.rep_spec ⟨0, mem_univ _⟩ hr0 x.2).1

end IGBlueprint.Lib.N37_2Fin
