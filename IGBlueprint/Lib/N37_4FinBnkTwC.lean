import IGBlueprint.Lib.N37_4FinBnkTwB
import IGBlueprint.Lib.N37_4FinGrpMst
import IGBlueprint.Lib.N37_4FinGrpLcs

/-!
# Node 37.4, `TwinRead`: the assembly of the steps
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Prop (Twin)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N28_4Fin (Pr cw)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open QuantumZipper (H)

variable {U : Window} {a q : Ray} {p : Seed} {θ : Fin 2 → ℝ}

/-- A way to infinity is a closed set. -/
theorem closed_way {γ : ℝ → ℂ} (hc : Continuous γ) (hi : Tendsto γ atTop (Bornology.cobounded ℂ)) : IsClosed (γ '' Ici 0) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨S, hS⟩ := eventually_atTop.1 (tendsto_norm_cobounded_atTop.comp hi |>.eventually_gt_atTop (‖z‖ + 1))
  have h1 : z ∈ closure (γ '' Icc 0 S) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨w, ⟨s, hs, rfl⟩, h2⟩ := Metric.mem_closure_iff.1 hz (min ε 1) (lt_min hε one_pos)
    refine ⟨_, ⟨s, ⟨hs, ?_⟩, rfl⟩, h2.trans_le (min_le_left _ _)⟩
    by_contra! hc
    have h3 : ‖z‖ + 1 < ‖γ s‖ := hS s hc.le
    have h4 : dist z (γ s) < 1 := h2.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h4
    have h5 := norm_sub_norm_le (γ s) z
    rw [norm_sub_rev] at h5
    linarith
  exact image_mono Icc_subset_Ici_self ((isCompact_Icc.image hc).isClosed.closure_subset h1)

theorem open_times {d : SlitFace} {v : SlitView} {N : Nest} {w₁ w₂ : ℝ} {i : Cix} {e₀ : PlaneRay} {s₀ t₀ : ℝ}
    (S : Serves (U := U) (a := a) d v N w₁ w₂ i e₀ s₀ t₀) {u : ℝ × ℝ} (ho : d.opens = some u) : u.1 ≤ i.t ∧ u.2 ≤ i.t := by
  have h1 := S.opens
  rw [ho] at h1
  unfold opn at h1
  split_ifs at h1 with h2
  obtain rfl := Option.some.inj h1
  have L := S.stg.lst
  exact ⟨L.st (L.s0.1.lt_of_ne' h2), L.tt (L.t0.1.lt_of_ne' fun h => h2 ((L.zero_iff S.stg.m.ln).2 h))⟩

/-- **For one second ray**: the steps give the initial part of the response. -/
theorem read_one (hF : FreeStep) (hP : PastStep) (hE : EndStep) (hw : Wts p θ) {h : Fld U} (H2 : Two U a q)
    (hex : Exhausts U (exhauster U)) {R : Ray → Ray → PlaneField → Prop} {G : (i : Cix) → Fld i.N.middle.inside → Curve}
    (hR : ∀ S B g, R S B g → (∀ e, Fine e → S = e.sequence → ∀ i : Cix, i.Ok → i.Fits e → Meets p θ i (G i) e B g) ∧ Apart p (θ 0) (θ 1) S B)
    (htw : ∀ a' b, Pr (cw a') (cw b) → insideCompactly (cw b) U → ∃ e B g M, Twin p (θ 0) (θ 1) h a q (cw a') e B g M)
    (haw : ∀ i j k, Pr (cw i) (cw j) → Pr (cw j) (cw k) → insideCompactly (cw k) U →
      ∀ e₀ B₀ g₀ M₀, Twin p (θ 0) (θ 1) h a q (cw j) e₀ B₀ g₀ M₀ →
        ∀ T, (∀ u < T, e₀.η u ∈ points (cw j)) → e₀.η T ∉ points (cw j) → Free e₀ T (cw i) →
          ∃ e B g M, Twin p (θ 0) (θ 1) h a q (cw i) e B g M ∧ R e.sequence B g ∧
            (∀ t ≤ T, e.η t = e₀.η t) ∧ ∀ t ≥ T, e.η t ∉ closure (points (cw i)))
    {d : SlitFace} (hd : d.valid p U a) (he : Enters U q d.C) {v : SlitView} {N : Nest} {w₁ w₂ : ℝ} {i : Cix} {e₀ : PlaneRay} {s₀ t₀ : ℝ}
    (S : Serves (U := U) (a := a) d v N w₁ w₂ i e₀ s₀ t₀) {L : ℂ → ℂ} {α : ℂ → ℝ} (hL : (i.view e₀).lifts L α)
    (hf : Fair p.q (wl p θ) (wr p θ) i.N (G i) (restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L α (restrictField d.C h)))) :
    (Curve.const ((i.view e₀).f (pt 0))).join ((G i (restrictField i.N.middle.inside
      ((i.view e₀).field p (θ 1) L α (restrictField d.C h)))).map (i.view e₀).f) ∈ (resp U q d.C).initial := by
  have r := H2.r
  have ha := S.stg.m.live
  -- the compact set which the window has to contain
  obtain ⟨K₁, hK₁, hc₁, hk₁, hq₀, hq₁, hq₂⟩ : ∃ K₁ ⊆ points U, IsCompact K₁ ∧ IsConnected K₁ ∧ (0 : ℂ) ∈ K₁ ∧
      (∀ z ∈ K₁, z = 0 ∨ ∃ u σ, d.opens = some u ∧ Hit U a q u σ ∧ ∃ τ ≤ σ, z = posAt U q τ) ∧
      ∀ u, d.opens = some u → ∃ σ, Hit U a q u σ ∧ ∀ τ ≤ σ, posAt U q τ ∈ K₁ := by
    rcases ho : d.opens with _ | u
    · exact ⟨{0}, singleton_subset_iff.2 r.zero, isCompact_singleton, isConnected_singleton, rfl, fun z hz => Or.inl hz, fun u hu => by cases hu⟩
    · obtain ⟨σ, hσ⟩ := (H2.enters_iff hd).1 he u ho
      obtain ⟨k1, k2⟩ := past_cc H2.fine hσ.1
      refine ⟨_, ?_, k1, k2, mem_insert _ _, ?_, fun u' hu' => ⟨σ, by cases hu'; exact hσ, fun τ hτ => Or.inr ⟨τ, hτ, rfl⟩⟩⟩
      · rintro _ (rfl | ⟨t, ht, rfl⟩)
        · exact r.zero
        · exact H2.fine.walks.pos_mem (N28_2Fin.low_alive hσ.1 ht)
      · rintro _ (rfl | ⟨t, ht, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨u, σ, rfl, hσ, t, ht, rfl⟩
  obtain ⟨hc₂, hk₂⟩ := past_cc r.fine ha
  set K₂ : Set ℂ := insert 0 (posAt U a '' Iic (i.t : ℝ)) with hK₂
  have hK₂U : K₂ ⊆ points U := by
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact r.zero
    · exact r.fine.walks.pos_mem (N28_2Fin.low_alive ha ht)
  have htr : e₀.trace i.t = K₂ := S.stg.m.trace r.fine
  obtain ⟨c, h', b, cv, hh, hb, hcI, hcb, hbig⟩ := S.big
  rw [htr] at hcb
  obtain ⟨S₀, hc₃, hk₃, hS₀, ⟨w₀, hw₀, hw₀'⟩, hS₁⟩ := cap_set cv hh hb hcI hcb
  have hcS : i.cap e₀ ⊆ S₀ := fun z hz => by
    have h1 : pt z ∈ pt '' S₀ := by rw [hS₀]; exact hbig (mem_image_of_mem _ hz)
    obtain ⟨w, hw, h2⟩ := h1
    rwa [← OnePoint.coe_injective h2]
  have hdU : points d.C ⊆ points U := by
    obtain ⟨z₀, -, h3⟩ := hd.1
    rw [h3]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  set K : Set ℂ := (K₁ ∪ K₂) ∪ S₀ with hK
  have hKc : IsCompact K := (hc₁.union hc₂).union hc₃
  have hKk : IsConnected K := (hk₁.union ⟨0, hq₀, mem_insert _ _⟩ hk₂).union ⟨w₀, Or.inr hw₀, hw₀'⟩ hk₃
  have hKU : K ⊆ points U := union_subset (union_subset hK₁ hK₂U) (hS₁.trans (union_subset hdU hK₂U))
  obtain ⟨j, k, hjk, hk, hKj⟩ := N29_8Prop.exists_window hex hKc hKU
  have hjU : insideCompactly (cw j) U := ⟨hjk.2.2.2.1.1, hjk.2.2.2.1.2.trans (subset_closure.trans hk.2)⟩
  obtain ⟨e₁, B₁, g₁, M₁, w⟩ := htw j k hjk hk
  obtain ⟨T, hT, h1, h2⟩ := exists_exit r hjU hjk.1
  have hiT : (i.t : ℝ) < T := by
    by_contra! hc
    exact h2 (hKj (Or.inl (Or.inr (Or.inr ⟨T, hc, rfl⟩))))
  -- the twin has the positions of the ray up to the exit
  have h3 : ∀ u < T, e₁.η u = posAt U a u := fun u hu => by
    have hu' := N28_2Fin.low_alive hT hu.le
    have m := mate_of_twin w hu' fun s hs => by
      have hs' := N28_2Fin.low_alive hu' hs
      rw [r.fine.walks.exp_logPath hs' (r.fine.ne_zero hs')]; exact h1 s (hs.trans_lt hu)
    exact (m.eta r.fine le_rfl).symm
  have h4 : e₁.η T = posAt U a T := by
    have c1 : Tendsto e₁.η (𝓝[<] T) (𝓝 (e₁.η T)) := (N29_7Fin.eta_cont w.fine).continuousAt.continuousWithinAt
    have c2 : Tendsto (posAt U a) (𝓝[<] T) (𝓝 (posAt U a T)) := (r.fine.walks.continuousAt_pos hT).continuousWithinAt
    exact tendsto_nhds_unique c1 (c2.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (h3 u hu).symm))
  have h5 : ∀ u ≤ T, e₁.η u = posAt U a u := fun u hu => by rcases hu.eq_or_lt with rfl | hu; exacts [h4, h3 u hu]
  -- the way to infinity
  obtain ⟨e₂, m₂⟩ := r.mate T hT
  have h6 : ∀ u ≤ T, e₂.η u = posAt U a u := fun u hu => (m₂.eta r.fine hu).symm
  have ht₂ : e₂.trace T = e₁.trace T := by
    show insert 0 _ = insert 0 _
    congr 1; exact image_congr fun u hu => by rw [h5 u hu, h6 u hu]
  have hK₂T : K₂ ⊆ e₂.trace T := by
    rw [m₂.trace r.fine]
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hiT.le))
  obtain ⟨γ, g1, g2, g3, g4⟩ := hF r hd m₂ cv hh hb hcI
    (fun x hx => by obtain ⟨w, hw, h⟩ := hcb x hx; exact ⟨w, hK₂T hw, h⟩) (by
      rw [h6 T le_rfl, ← hS₀]
      rintro ⟨z, hz, hz'⟩
      exact h2 (hKj (Or.inr (by rwa [← OnePoint.coe_injective hz']))))
  have g5 : ∀ s > 0, γ s ∉ S₀ := fun s hs hc => (g4 s hs).2 (by rw [← hS₀]; exact mem_image_of_mem pt hc)
  have hγcl : IsClosed (γ '' Ici 0) := closed_way g1 g3
  have hγK : K ⊆ points (cw j) \ γ '' Ici 0 := by
    refine fun z hz => ⟨hKj hz, ?_⟩
    rintro ⟨s, hs, rfl⟩
    rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with rfl | hs
    · rw [g2, h6 T le_rfl] at hz; exact h2 (hKj hz)
    · have g6 := (g4 s hs).1
      have g7 : γ s ∉ e₂.trace T := ext_sub _ _ g6
      rcases hz with (hz | hz) | hz
      · rcases hq₁ _ hz with hz | ⟨u, σ, ho, hσ, τ, hτ, hz⟩
        · exact g7 (by rw [hz]; exact mem_insert _ _)
        · obtain ⟨o1, o2⟩ := open_times S ho
          exact hP H2 m₂ (hd.2.1 u ho) (o1.trans hiT.le) (o2.trans hiT.le) hσ τ hτ (by rw [← hz]; exact g6)
      · exact g7 (hK₂T hz)
      · exact g5 s hs hz
  obtain ⟨i', hi', hik, hio⟩ := N28_4Fin.exists_cw hKc hKk ((cw j).isOpen.sdiff hγcl) hγK
  have hcj : closure (points (cw i')) ⊆ points (cw j) := hio.trans sdiff_subset
  have hPr : Pr (cw i') (cw j) := ⟨hi' (Or.inl (Or.inl hq₀)), hik, hjk.2.1, ⟨N28_4Fin.compact_cw _, hcj⟩, N28_4Fin.compact_cw _⟩
  obtain ⟨e, B, g, M, w', hRe, n1, n2⟩ := haw i' j k hPr hjk hk e₁ B₁ g₁ M₁ w T (fun u hu => by rw [h3 u hu]; exact h1 u hu) (by rw [h4]; exact h2)
    ⟨γ, g1, by rw [g2, h4, h6 T le_rfl], g3, fun s hs => ⟨fun hc => (hio hc).2 ⟨s, hs.le, rfl⟩, by rw [← ht₂]; exact ext_sub _ _ (g4 s hs).1⟩⟩
  have n3 : ∀ t ≤ T, e.η t = posAt U a t := fun t ht => (n1 t ht).trans (h5 t ht)
  have n4 : ∀ t ≤ (i.t : ℝ), e.η t = e₀.η t := fun t ht => by rw [n3 t (ht.trans hiT.le), S.stg.m.eta r.fine ht]
  have n7 : ∀ u ≥ (i.t : ℝ), e.η u ∉ i.cap e₀ := fun u hu => by
    rcases le_or_gt u T with h | h
    · rw [n3 u h]; exact S.off r hd (N28_2Fin.low_alive hT h)
    · exact fun hc => n2 u h.le (subset_closure (hi' (Or.inr (hcS hc))))
  obtain ⟨m1, m2⟩ := hR _ _ _ hRe
  refine hE hw H2 hd he S w' m2 ⟨N28_4Fin.compact_cw _, hcj.trans (subset_closure.trans hjU.2)⟩ (fun u hu => hi' (Or.inl (Or.inr (Or.inr ⟨u, hu, rfl⟩))))
    (fun z hz => hi' (Or.inr (closure_minimal hcS hc₃.isClosed hz))) (fun u hu => ?_) n7 (m1 e w'.fine rfl i S.ok (S.fits w'.fine n4 n7)) hL hf
  obtain ⟨σ, hσ, hσ'⟩ := hq₂ u hu
  exact ⟨σ, hσ, fun τ hτ => hi' (Or.inl (Or.inl (hσ' τ hτ)))⟩

/-- **`TwinRead` from its steps.** -/
theorem twinRead_of (hPM : PlaneMeet) (hI : IndexStep) (hF : FreeStep) (hP : PastStep) (hFair : FairStep) (hE : EndStep) : TwinRead := by
  intro hTwin
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  obtain ⟨hp, hk, hUm, h0, h01, h1, -⟩ := id hd
  have hθ : (can U p θ).θ = θ := rfl
  rw [hθ] at h01 h1
  have h0 : 0 ≤ θ 0 := h0
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hk.2
  have hlam : 0 < lam p.q := N9_5Fin.lam_pos hk.1
  have hw := (lt_div_iff₀ hσ).1 h1
  have hW : Wts p θ := ⟨hp, hk, hk.2, sub_pos.2 h01, by linarith⟩
  have hready : (Word.adjacent (wl p θ) (wr p θ)).ready := N5_2.ready_of_legal (N7_1.legal_adj
    (by unfold wl; have := div_pos (sub_pos.2 (show (θ 1 - θ 0) * p.σ < p.r by nlinarith)) hlam; linarith)
    (by unfold wr; have := div_pos (mul_pos (sub_pos.2 h01) hσ) hlam; linarith))
  have hG : ∀ i : Cix, ∃ G : Fld i.N.middle.inside → Curve, i.Ok → atOpening i.N p.q (Word.adjacent (wl p θ) (wr p θ)) G := fun i => by
    by_cases hi : i.Ok
    · obtain ⟨G, hG⟩ := N37_3.exists_atOpening hk.1 hready hi.valid
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => default, fun h => absurd h hi⟩
  choose G hG using hG
  set R : Ray → Ray → PlaneField → Prop := fun S B g =>
    (∀ e, Fine e → S = e.sequence → ∀ i : Cix, i.Ok → i.Fits e → Meets p θ i (G i) e B g) ∧ Apart p (θ 0) (θ 1) S B with hRd
  have t1 := hTwin (can U p θ) m Q hd (Q := R) fun P' h' γ' hg => by
    filter_upwards [hPM hW (fun i hi => hG i hi) P' h' γ' hg, ae_apart hp hk.2 ⟨sub_pos.2 h01, by linarith⟩ P' h' γ' hg] with x a1 a2
    exact ⟨a1, a2⟩
  have hQ : IsProbabilityMeasure Q := isProb hd
  have hUz : LQGMetric.ZBAdmissible U := hUm.1.2
  have t2 := fibre_can hK (R := fun z => _ ∧ _ ∧ _) (t1.and ((ae_two (can U p θ) m Q hd).and (ae_pairs (can U p θ) m Q hd)))
  have t3 := ae_of_ae_map measurable_fst.aemeasurable (ae_fibre faceStep passStep measStep fieldStep (localStep passStep) hd hK)
  have t4 := ae_of_ae_map measurable_fst.aemeasurable (bankMean (can U p θ) m Q hd K hK)
  filter_upwards [t2, t3, t4, fibre_std hK hd, ae_rays (can U p θ) m Q hd] with z k1 ⟨D₀, GG, F⟩ k2 k3 r d hdv hi hne M hM v hv N hN hNI
  have hr : ∀ C, Face U z.1 C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  have hC : Face U z.1 d.C := hdv.1
  have hadm : LQGMetric.ZBAdmissible d.C := InteractingSLE.GFF.zbAdmissible_mono hC.le hUz
  have hpr : IsProbabilityMeasure (arrival d.C (K z.1)) := F.prob_arrival hr hC hne
  obtain ⟨L, α, hL⟩ := k2 d hdv hi M hM v hv
  obtain ⟨i, e₀, s₀, t₀, S, hH⟩ := hI r hdv hv hN hNI hready
  obtain ⟨L', α', hL'⟩ := hH hM.1 hL
  have hflat : i.N.outer.flat ⊆ (i.view e₀).I := fun x hx => ⟨by
      have := hx.1; have := S.ok.h₄; change -(i.a₃ : ℝ) ≤ x at *; linarith, by
      have := hx.2; have := S.ok.h₄; change x ≤ (i.a₃ : ℝ) at *; linarith⟩
  refine ⟨i.view e₀, i.N, L', α', S.valid, S.ok.valid, hflat, S.cov, hL', fun G' hG' => ?_⟩
  have hac := bank_ac (J := arrival d.C (K z.1)) hadm ⟨hC.nonempty, hadm⟩ hM.1
    (green_of_mean hadm hM.1 ((F.arrival_snd hr hC hne).trans hM.2)) S.valid hL' S.ok.valid hflat
  have hmf : Measurable fun x : Reply d.C => restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L' α' x.2) :=
    (N37_3.measurable_restrict_middle S.ok.valid).comp ((measurable_viewField S.valid hL'.1).comp measurable_snd)
  have hms : Measurable fun x : Curve × HField => restrictField i.N.middle.inside x.2 :=
    (N37_3.measurable_restrict_middle S.ok.valid).comp measurable_snd
  have hfair := ae_of_ae_map hmf.aemeasurable (hac.ae_le (hFair hk hk.2 hready S.ok.valid (hG i S.ok)))
  have hver : ∀ᵐ x ∂arrival d.C (K z.1), G' (restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L' α' x.2)) =
      G i (restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L' α' x.2)) := by
    refine ae_of_ae_map hmf.aemeasurable (hac.ae_le ((ae_map_iff hms.aemeasurable (measurableSet_eq_fun hG'.1 (hG i S.ok).1)).2 ?_))
    filter_upwards [hG'.2, (hG i S.ok).2] with x b1 b2
    rw [b1, b2]
  have hmain : ∀ᵐ x ∂arrival d.C (K z.1), Fair p.q (wl p θ) (wr p θ) i.N (G i)
      (restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L' α' x.2)) →
        (Curve.const ((i.view e₀).f (pt 0))).join ((G i (restrictField i.N.middle.inside
          ((i.view e₀).field p (θ 1) L' α' x.2))).map (i.view e₀).f) ∈ x.1.initial := by
    refine F.ae_arrival k3 hr hC ?_
    filter_upwards [k1] with y ⟨b1, b2, b3⟩ he hf
    exact read_one hF hP hE hW b2.1 (b3.1 0).1.ex (fun _ _ _ h => h) b3.2 b1 hdv he S hL'.1 hf
  filter_upwards [hfair, hver, hmain] with x c1 c2 c3
  rw [c2]; exact c3 c1

end IGBlueprint.Lib.N37_4Fin
