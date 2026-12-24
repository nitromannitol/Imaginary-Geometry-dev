import IGBlueprint.Lib.N11_4SscSpa

/-! # Node 11.4, `SepStep`: the proof

The path so far `P` runs from the first end `φ 0` of the lane into it; the first stroke `σ` goes on from its tip to the flank, at `φ (t rq)`. The rail of the gate
`0` on the flank, `φ (t r₀)`, comes before: else the transverse of the gate with the first part of `P` would cut the stroke off the goal, which `Past` joins to it
(`lane_sep`). Then `P ∪ σ` cuts the part of the flank between `0` and `rq`, which the gate and the seen part touch, off the far end and the flank beyond `rq`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sdp
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ H : ℝ} {z : Pt} {σ : Curve} {g : ℂ → Sph} {r : ℝ} {φ : SphereMap} {V : Region} {S : Set Sph}

theorem sep_one (h : Ready Φ N₀ B₀ z) (hP : Posed Φ univ z) (f : z.μ = .fresh) (hs : Stroke Φ z σ) (hb : σ.finish ∉ Φ.V Φ.b) (Sg : Seat Φ H z 0 g)
    (hH : H < Φ.h (gEnd Φ 0)) (hr : 0 < r) (L : Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (chartSide Φ.i Φ.s) φ V) (hV : z.d.region ⊆ V)
    (hS : IsPreconnected S) (hSV : S ⊆ closure V) (hd : Disjoint S (z.P.trace ∪ σ.trace))
    (hy : (S ∩ closure (seenOf (z.d.region \ σ.trace) (g rCenter) r)).Nonempty) (far : Far Φ z σ S) : False := by
  have hwal : wal Φ z.y = (flk Φ z.x z.y Φ.s).trace := wal_eq z.x z.y
  have hi : z.μ ≠ .idle := by simp [f]
  have lk := linked h hi
  have boxed := (h.fresh f).1
  obtain ⟨φ', V', L', hPV', hV'⟩ := h.lane
  have c_reg : g rCenter ∈ z.d.region := Sg.inside (mem_image_of_mem g center_mem)
  have eV : V' = V := lane_eq L' L ⟨_, hV' c_reg, hV c_reg⟩
  have hPV : z.P.trace ⊆ closure V := by rw [lk.path, ← eV]; exact hPV'
  have hgoal : φ pole = z.d.goal := by rw [L.goal, ends_turn Φ, h.goal]
  have gP : z.d.goal ∉ z.P.trace := hP.goal ▸ hP.aim
  have stop2 := hs.stop.resolve_left fun h1 => hb h1.2.1
  have gcore : z.d.goal ∈ core Φ Φ.b := by
    rw [h.goal]
    show low _ (Φ.b.turn (Φ.b.turn (pt 0)))
    rw [N11_4Avc.turn_turn]
    exact Or.inl rfl
  have gσ : z.d.goal ∉ σ.trace := fun h1 => disjoint_left.1 stop2.2.2.2 h1 gcore
  have gT : ∀ p ∈ withRails, g p ≠ z.d.goal := fun p hp e => by
    have n := seat_ne Sg hH hp
    rcases hP.goal_end with e' | e'
    exacts [n.1 (e.trans e'), n.2 (e.trans e')]
  obtain ⟨p₁, hp₁, p₂, hp₂, b1, b2⟩ := rails0 Sg boxed
  have w1 : g p₁ ∈ (flk Φ z.x z.y Φ.s).trace := hwal ▸ b1.1
  have Pst : z.P.start = φ (realPt ((chartSide Φ.i Φ.s).sign * 0)) := by rw [zero_pt L]; exact hP.start
  have Pst_mem : z.P.start ∈ z.P.trace := N7_3Fin.start_mem _
  rcases wall_pt L w1 with e1 | ⟨r₀, r0n, e1⟩
  · exact gT p₁ (trans_sub hp₁) (e1.trans hgoal)
  have r0p : 0 < r₀ := lt_of_le_of_ne r0n fun e => b1.2 (by rw [e1, ← e, ← Pst]; exact Pst_mem)
  have w2 : σ.finish ∈ (flk Φ z.x z.y Φ.s).trace := hwal ▸ stop2.1
  have σfP : σ.finish ∉ z.P.trace := fun h1 => by
    have := hs.meet ⟨N7_3Fin.finish_mem _, h1⟩
    exact absurd (hs.simple I0 I1 (mem_singleton_iff.1 this).symm) (by norm_num)
  rcases wall_pt L w2 with e2 | ⟨rq, rqn, e2⟩
  · exact gσ (by rw [← hgoal, ← e2]; exact N7_3Fin.finish_mem _)
  have rqp : 0 < rq := lt_of_le_of_ne rqn fun e => σfP (by rw [e2, ← e, ← Pst]; exact Pst_mem)
  have off := Sg.off σ hs
  have regP : ∀ {q}, q ∈ z.d.region → q ∉ z.P.trace := fun hq h1 => (hP.off_cut hq).2 (Or.inr h1)
  have launchV : z.d.launch ∈ closure V := by rw [hP.tip]; exact hPV (N7_3Fin.finish_mem _)
  have σV : σ.trace ⊆ closure V := trace_sub (by rw [hs.start]; exact launchV) (wall_cl L w2)
    fun q hq => (hs.inside hq).elim (fun h1 => subset_closure (hV h1)) fun h1 => wall_cl L (hwal ▸ h1)
  have gV : ∀ p ∈ withRails, g p ∈ closure V := fun p hp => closure_mono (Sg.inside.trans hV) (seat_cl Sg hp)
  have σst : σ.start = z.d.launch := hs.start
  -- the rail on the flank comes before the end of the stroke
  have step1 : r₀ < rq := by
    rcases lt_trichotomy r₀ rq with h4 | h4 | h4
    · exact h4
    · exact absurd (⟨p₁, trans_sub hp₁, by rw [e1, e2, h4]⟩ : σ.finish ∈ g '' withRails) (disjoint_left.1 off (N7_3Fin.finish_mem σ))
    exfalso
    obtain ⟨K, hK, hKr, hKT, hKl, hKg⟩ := Sg.past rfl
    have u1P : z.u.1.trace ⊆ z.P.trace := by
      rw [lk.path, way, N7_3Fin.trace_join (way_links h).2, N7_3Fin.trace_join (way_links h).1]
      exact subset_union_right.trans subset_union_left
    obtain ⟨τ, hτ, eτ⟩ := u1P b2
    have Pfin : ∀ s ∈ Icc 0 τ, z.P.run s = z.d.launch → False := fun s hs' e => by
      have e3 : s = 1 := hP.simple ⟨hs'.1, hs'.2.trans hτ.2⟩ I1 (e.trans hP.tip)
      have e4 : τ = 1 := le_antisymm hτ.2 (e3 ▸ hs'.2)
      rw [e4] at eτ
      exact disjoint_left.1 off (N7_3Fin.start_mem σ) ⟨p₂, trans_sub hp₂, by rw [← eτ, σst, hP.tip]; rfl⟩
    refine lane_sep L (M := g '' transverse ∪ z.P.run '' Icc 0 τ) (S := σ.trace ∪ insert z.d.goal (insert z.d.launch K))
      ((tr_closed Sg).union (part_closed _ _)) ((tr_conn Sg).union (g p₂) (mem_image_of_mem g hp₂) ⟨τ, ⟨hτ.1, le_rfl⟩, eτ⟩ (part_conn _ _))
      (union_subset (fun q ⟨p, hp, e⟩ => e ▸ gV p (trans_sub hp)) ((image_mono (Icc_subset_Icc le_rfl hτ.2)).trans hPV)) ?_ ?_ ?_
      (r₁ := 0) (u := rq) (r₂ := r₀) (Or.inr ⟨0, ⟨le_rfl, hτ.1⟩, Pst⟩) (Or.inl ⟨p₁, hp₁, e1⟩) (Or.inl (e2 ▸ N7_3Fin.finish_mem _)) rqp h4
      (Or.inl (Or.inr (Or.inl hgoal)))
    · have k1 : IsPreconnected (insert z.d.goal (insert z.d.launch K)) :=
        hK.subset_closure ((subset_insert _ _).trans (subset_insert _ _)) (insert_subset hKg (insert_subset hKl subset_closure))
      exact (trace_conn σ).union z.d.launch (σst ▸ N7_3Fin.start_mem σ) (Or.inr (Or.inl rfl)) k1
    · exact union_subset σV (insert_subset (hgoal ▸ pole_cl L) (insert_subset launchV (hKr.trans (hV.trans subset_closure))))
    · refine disjoint_left.2 fun q hq hqM => ?_
      have hT : q ∈ g '' transverse → q ∈ g '' withRails := fun h1 => image_mono trans_sub h1
      rcases hq with hq | rfl | rfl | hq
      · rcases hqM with h1 | ⟨s, hs', e⟩
        · exact disjoint_left.1 off hq (hT h1)
        · have := hs.meet ⟨hq, e ▸ ⟨s, ⟨hs'.1, hs'.2.trans hτ.2⟩, rfl⟩⟩
          exact Pfin s hs' (e.trans ((mem_singleton_iff.1 this).trans σst))
      · rcases hqM with ⟨p, hp, e⟩ | ⟨s, hs', e⟩
        · exact gT p (trans_sub hp) e
        · exact gP (e ▸ ⟨s, ⟨hs'.1, hs'.2.trans hτ.2⟩, rfl⟩)
      · rcases hqM with h1 | ⟨s, hs', e⟩
        · exact disjoint_left.1 off (σst ▸ N7_3Fin.start_mem σ) (hT h1)
        · exact Pfin s hs' e
      · rcases hqM with h1 | ⟨s, hs', e⟩
        · exact disjoint_left.1 hKT hq h1
        · exact regP (hKr hq) (e ▸ ⟨s, ⟨hs'.1, hs'.2.trans hτ.2⟩, rfl⟩)
  -- the seen part, the gate and its rail on the flank
  obtain ⟨y, hyS, hyO⟩ := hy
  set O := seenOf (z.d.region \ σ.trace) (g rCenter) r with hO
  have n := seat_ne Sg hH (rect_sub center_mem)
  have cO : g rCenter ∈ O := mem_connectedComponentIn ⟨⟨c_reg, fun h1 => disjoint_left.1 off h1 (mem_image_of_mem g (rect_sub center_mem))⟩,
    mem_band.2 ⟨n.1, n.2, by rw [sub_self, abs_zero]; exact hr.le⟩⟩
  have A1 : IsPreconnected (insert y O) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hyO subset_closure)
  have A2 : IsPreconnected (insert (g p₁) (g '' rect)) :=
    (rc_conn Sg).subset_closure (subset_insert _ _) (insert_subset (seat_cl Sg (trans_sub hp₁)) subset_closure)
  have A3 := A1.union (g rCenter) (Or.inr cO) (Or.inr (mem_image_of_mem g center_mem)) A2
  have A4 := hS.union y hyS (Or.inl (Or.inl rfl)) A3
  set S₀ := S ∪ (insert y O ∪ insert (g p₁) (g '' rect)) with hS₀
  have OV : O ⊆ z.d.region \ σ.trace := fun q hq => (seen_sub _ _ _ hq).1
  have S₀V : S₀ ⊆ closure V := union_subset hSV (union_subset (insert_subset (hSV hyS) fun q hq => subset_closure (hV (OV hq).1))
    (insert_subset (wall_cl L w1) fun q hq => subset_closure (hV (Sg.inside hq))))
  have S₀d : Disjoint S₀ (z.P.trace ∪ σ.trace) := by
    refine disjoint_left.2 fun q hq hqA => ?_
    rcases hq with hq | (rfl | hq) | (rfl | ⟨p, hp, rfl⟩)
    · exact disjoint_left.1 hd hq hqA
    · exact disjoint_left.1 hd hyS hqA
    · rcases hqA with h1 | h1
      exacts [regP (OV hq).1 h1, (OV hq).2 h1]
    · rcases hqA with h1 | h1
      exacts [b1.2 h1, disjoint_left.1 off h1 ⟨p₁, trans_sub hp₁, rfl⟩]
    · rcases hqA with h1 | h1
      exacts [regP (Sg.inside ⟨p, hp, rfl⟩) h1, disjoint_left.1 off h1 ⟨p, rect_sub hp, rfl⟩]
  have fin : ∀ S' : Set Sph, IsPreconnected S' → S₀ ⊆ S' → S' ⊆ closure V → Disjoint S' (z.P.trace ∪ σ.trace) →
      (φ pole ∈ S' ∨ ∃ v, rq < v ∧ φ (realPt ((chartSide Φ.i Φ.s).sign * v)) ∈ S') → False := fun S' k1 k2 k3 k4 k5 =>
    lane_sep L ((trace_closed _).union (trace_closed _)) ((trace_conn _).union σ.start (by rw [σst, hP.tip]; exact N7_3Fin.finish_mem _)
      (N7_3Fin.start_mem σ) (trace_conn _)) (union_subset hPV σV) k1 k3 k4 (Or.inl (Pst ▸ Pst_mem)) (Or.inr (e2 ▸ N7_3Fin.finish_mem _))
      (k2 (Or.inr (Or.inr (e1 ▸ Or.inl rfl)))) r0p step1 k5
  rcases far with far | ⟨t₀, ht₀, t₁, ht₁, e0, lt, w⟩
  · have gS : z.d.goal ∈ closure S₀ := closure_mono subset_union_left (by rw [← hgoal, L.goal]; exact far)
    refine fin (insert z.d.goal S₀) (A4.subset_closure (subset_insert _ _) (insert_subset gS subset_closure)) (subset_insert _ _)
      (insert_subset (hgoal ▸ pole_cl L) S₀V) ?_ (Or.inl (hgoal ▸ Or.inl rfl))
    refine disjoint_left.2 fun q hq hqA => ?_
    rcases hq with rfl | hq
    · rcases hqA with h1 | h1
      exacts [gP h1, gσ h1]
    · exact disjoint_left.1 S₀d hq hqA
  · have ww : (Φ.a.outward (flk Φ z.x z.y Φ.s)).run t₁ ∈ (flk Φ z.x z.y Φ.s).trace := by
      rw [← N12_2Fin.out_trace Φ.a]; exact ⟨t₁, ht₁, rfl⟩
    rcases wall_pt L ww with e3 | ⟨v, hv, e3⟩
    · exact fin S₀ A4 subset_rfl S₀V S₀d (Or.inl (e3 ▸ Or.inl w))
    · have gt : rq < v := not_le.1 fun hv' => (not_le.2 lt) ((lane_order L hv rqn ht₁ ht₀ e3 (e0.trans e2)).2 hv')
      exact fin S₀ A4 subset_rfl S₀V S₀d (Or.inr ⟨v, gt, e3 ▸ Or.inl w⟩)

/-- **`SepStep`**, for schemes whose labels are valid. -/
theorem sepStep_of {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) {i : Bool} {k : ℝ} {p : Profile} :
    SepStep Adm i k p := by
  filter_upwards [eventually_ge_atTop 0] with L hL A hA J₀ J₁ h₀ h₁ s N₀ B₀ H
  refine ⟨max (80 * L) (H + 1), ?_⟩
  intro C D D₀ D₁ Φ hΦ z h f σ hs hb g Sg r hr φ V L' hV S hS hSV hd hy far
  have G := N11_4Sdc.geo_of (Φ := Φ) (hv p L A hA) h₀ h₁ (le_max_left _ _) hΦ
  have hP : Posed Φ univ z := by
    have := N11_4Ssa.posed G h₀ h
    rwa [zone_univ (by simp [f])] at this
  have hH : H < Φ.h (gEnd Φ 0) := (lt_add_one H).trans_le (((le_max_right _ _).trans hΦ.deep).trans (deep_le hL _))
  exact sep_one h hP f hs hb Sg hH hr L' hV hS hSV hd hy far

/-- The same for the schemes of the theorem. -/
theorem sepStep_used {i : Bool} {k : ℝ} {p : Profile} : SepStep N11_4Gek.AdmUsedK i k p := sepStep_of fun _ _ _ h => h.used.1.redraw.1

/-- **`PocketStepW` from `RestStep` alone.** -/
theorem pocketStepW_rest {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) {i : Bool} {k : ℝ} {p : Profile}
    (hR : RestStep Adm i k p) : PocketStepW Adm i k p :=
  pocketStepW_of_cut hv (sepStep_of hv) hR

/-- The same for the schemes of the theorem. -/
theorem pocketStepW_rest_used {i : Bool} {k : ℝ} {p : Profile} (hR : RestStep N11_4Gek.AdmUsedK i k p) : PocketStepW N11_4Gek.AdmUsedK i k p :=
  pocketStepW_rest (fun _ _ _ h => h.used.1.redraw.1) hR

end IGBlueprint.Lib.N11_4Ssn
