import IGBlueprint.Lib.PrintedP11Stay
import IGBlueprint.Lib.N29_11FinTrans
import IGBlueprint.Lib.N28_4FinFresh

/-!
# IV 1.7 in a proper window: two flow lines from distinct points do not separate after merging

arXiv 1302.4738v2, Theorem 1.7 (ii), for two lines from distinct interior points of a proper window.
The lines end where they reach the boundary, so the statement is carried from the plane by stopped
traces. A shared stretch of two stopped traces of the plane lines goes on until one of the two
traces ends (`run_of_passages`). Countably many pairs of windows give countably many pairs of
stopped traces, and the property passes to every proper field. In the window the second trace is
chosen in a window which contains the first one, so that the second trace cannot end on the first,
and the common stretch reaches the end of the first trace (`window_reach`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N29_11Fin

/-! ### The curve of a stretch of a path -/

/-- The curve of the stretch `[s, u]` of a path. `a.piece s u` is this curve for `a.pos`. -/
private def pc (x : ℝ → ℂ) (s u : ℝ) : Curve := Curve.ofFun fun q => pt (x (s + (u - s) * q))

private theorem affine_mem {s u : ℝ} (h : s ≤ u) (y : unitInterval) :
    s + (u - s) * (y : ℝ) ∈ Icc s u := by
  have h0 := y.2.1
  have h1 := y.2.2
  constructor <;> nlinarith

private theorem pc_congr {x y : ℝ → ℂ} {s u : ℝ} (hsu : s ≤ u) (h : ∀ r ∈ Icc s u, x r = y r) :
    pc x s u = pc y s u := by
  have e : (fun p : RawCurve => ∀ q : unitInterval, p q = pt (x (s + (u - s) * q))) =
      fun p : RawCurve => ∀ q : unitInterval, p q = pt (y (s + (u - s) * q)) := by
    funext p
    exact propext (forall_congr' fun q => by rw [h _ (affine_mem hsu q)])
  unfold pc Curve.ofFun
  rw [e]

private def rc (x : ℝ → ℂ) {s u : ℝ} (hsu : s ≤ u) (hx : ContinuousOn x (Icc s u)) : RawCurve :=
  ⟨fun q => pt (x (s + (u - s) * (q : ℝ))),
    OnePoint.continuous_coe.comp (hx.comp_continuous (by fun_prop) (affine_mem hsu))⟩

private theorem pc_eq {x : ℝ → ℂ} {s u : ℝ} (hsu : s ≤ u) (hx : ContinuousOn x (Icc s u)) :
    pc x s u = Curve.ofRaw (rc x hsu hx) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

private theorem pc_finish {x : ℝ → ℂ} {s u : ℝ} (hsu : s ≤ u) (hx : ContinuousOn x (Icc s u)) :
    (pc x s u).finish = pt (x u) := by
  rw [pc_eq hsu hx, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  show pt (x (s + (u - s) * 1)) = pt (x u)
  rw [mul_one, add_sub_cancel]

private theorem pc_end {x y : ℝ → ℂ} {s u t v : ℝ} (hsu : s ≤ u) (htv : t ≤ v)
    (hx : ContinuousOn x (Icc s u)) (hy : ContinuousOn y (Icc t v)) (h : pc x s u = pc y t v) :
    x u = y v := by
  have h' := congrArg Curve.finish h
  rw [pc_finish hsu hx, pc_finish htv hy] at h'
  exact OnePoint.coe_injective h'

/-- A change of clock does not change the curve of a stretch. -/
private theorem pc_reparam {x y : ℝ → ℂ} {G : ℝ → ℝ} {s u : ℝ} (hsu : s < u)
    (hG : ContinuousOn G (Icc s u)) (hm : StrictMonoOn G (Icc s u))
    (hy : ContinuousOn y (Icc (G s) (G u))) (h : ∀ r ∈ Icc s u, y (G r) = x r) :
    pc x s u = pc y (G s) (G u) := by
  have htv : G s < G u := hm (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu
  have hvt : 0 < G u - G s := by linarith
  have hg : ∀ q : unitInterval, s + (u - s) * (q : ℝ) ∈ Icc s u := affine_mem hsu.le
  have hrange : ∀ r ∈ Icc s u, G r ∈ Icc (G s) (G u) := fun r hr =>
    ⟨hm.monotoneOn (left_mem_Icc.2 hsu.le) hr hr.1,
      hm.monotoneOn hr (right_mem_Icc.2 hsu.le) hr.2⟩
  have hx : ContinuousOn x (Icc s u) := (hy.comp hG hrange).congr fun r hr => (h r hr).symm
  have hmem : ∀ q : unitInterval, (G (s + (u - s) * (q : ℝ)) - G s) / (G u - G s) ∈ unitInterval :=
    fun q => by
      have := hrange _ (hg q)
      exact ⟨div_nonneg (by linarith [this.1]) hvt.le,
        (div_le_one hvt).2 (by linarith [this.2])⟩
  let φ : unitInterval → unitInterval := fun q => ⟨_, hmem q⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact ((hG.comp_continuous (by fun_prop) hg).sub continuous_const).div_const _
  have hφm : Monotone φ := fun q q' hq => by
    have hq' : s + (u - s) * (q : ℝ) ≤ s + (u - s) * (q' : ℝ) := by
      have : (q : ℝ) ≤ q' := hq
      nlinarith
    have := hm.monotoneOn (hg q) (hg q') hq'
    change (G (s + (u - s) * (q : ℝ)) - G s) / (G u - G s) ≤
      (G (s + (u - s) * (q' : ℝ)) - G s) / (G u - G s)
    exact div_le_div_of_nonneg_right (by linarith) hvt.le
  have h0 : φ 0 = 0 := by
    apply Subtype.ext
    change (G (s + (u - s) * 0) - G s) / (G u - G s) = 0
    rw [mul_zero, add_zero, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    apply Subtype.ext
    change (G (s + (u - s) * 1) - G s) / (G u - G s) = 1
    rw [mul_one, add_sub_cancel, div_self hvt.ne']
  have hcomp : rc x hsu.le hx = (rc y htv.le hy).comp ⟨φ, hφc⟩ := by
    ext q
    change pt (x (s + (u - s) * (q : ℝ))) =
      pt (y (G s + (G u - G s) * ((G (s + (u - s) * (q : ℝ)) - G s) / (G u - G s))))
    rw [mul_div_cancel₀ _ hvt.ne', add_sub_cancel]
    exact congrArg pt (h _ (hg q)).symm
  rw [pc_eq hsu.le hx, pc_eq htv.le hy, hcomp]
  exact Quot.sound (IGBlueprint.Lib.N5_2.matchCost_comp_zero _ hφc hφm h0 h1)

/-! ### Stopped traces -/

/-- Two stopped traces which share a stretch share it until one of the two ends. -/
private def Run (z w : ℂ) (c c' : Curve) : Prop := ∀ e T e' T', Stp e T c → Stp e' T' c' →
  ∀ s t u₀ v₀ : ℝ, s < u₀ → u₀ ≤ T → t < v₀ → v₀ ≤ T' →
    pc (pos e z) s u₀ = pc (pos e' w) t v₀ →
    ∃ u v, u ≤ T ∧ v ≤ T' ∧ s < u ∧ t < v ∧ pc (pos e z) s u = pc (pos e' w) t v ∧
      pos e z u = pos e' w v ∧ (u = T ∨ v = T')

private theorem Run.symm {z w : ℂ} {c c' : Curve} (h : Run z w c c') : Run w z c' c := by
  intro e T e' T' he he' s t u₀ v₀ h1 h2 h3 h4 hp
  obtain ⟨u, v, hu, hv, hsu, htv, hp', hpos, hend⟩ :=
    h e' T' e T he' he t s v₀ u₀ h3 h4 h1 h2 hp.symm
  exact ⟨v, u, hv, hu, htv, hsu, hp'.symm, hpos.symm, hend.symm⟩

private theorem cont_pos {e : PlaneRay} {T : ℝ} {c : Curve} (h : Stp e T c) (z : ℂ) :
    ContinuousOn (pos e z) (Iic T) := h.geo.2.2.1.add continuousOn_const

/-- Stopped rays with the same trace differ by a change of clock. -/
private theorem clock {e E : PlaneRay} {T S : ℝ} {c : Curve} (he : Stp e T c) (hE : Stp E S c) :
    ∃ G : ℝ → ℝ, Continuous G ∧ StrictMonoOn G (Iic T) ∧ G T = S ∧ (∀ r ≤ T, G r ≤ S) ∧
      (∀ r ≤ T, E.η (G r) = e.η r) ∧ ∀ y ≤ S, ∃ r ≤ T, G r = y := by
  obtain ⟨g, hg⟩ := iso_of_prefix he.geo hE.geo he.arc hE.arc (he.pre.trans hE.pre.symm)
  set G : ℝ → ℝ := fun r => (g ⟨min r T, min_le_right r T⟩ : ℝ) with hG
  have hGv : ∀ r : Iic T, G r = g r := fun r => by
    have : (⟨min (r : ℝ) T, mem_Iic.2 (min_le_right _ _)⟩ : Iic T) = r := Subtype.ext (min_eq_left r.2)
    simp only [hG, this]
  have hsurj : ∀ y ≤ S, ∃ r ≤ T, G r = y := fun y hy =>
    ⟨(g.symm ⟨y, hy⟩ : ℝ), (g.symm ⟨y, hy⟩).2, by rw [hGv, g.apply_symm_apply]⟩
  have hGm : StrictMonoOn G (Iic T) := fun a ha b hb hab => by
    rw [hGv ⟨a, ha⟩, hGv ⟨b, hb⟩]
    exact g.strictMono (show (⟨a, ha⟩ : Iic T) < ⟨b, hb⟩ from hab)
  have hGS : ∀ r ≤ T, G r ≤ S := fun r hr => by
    rw [hGv ⟨r, hr⟩]; exact (g ⟨r, hr⟩).2
  refine ⟨G, ?_, hGm, ?_, hGS, fun r hr => ?_, hsurj⟩
  · exact continuous_subtype_val.comp
      (g.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  · refine le_antisymm (hGS T le_rfl) ?_
    obtain ⟨r, hr, hrS⟩ := hsurj S le_rfl
    rw [← hrS]
    exact hGm.monotoneOn hr self_mem_Iic hr
  · rw [hGv ⟨r, hr⟩]; exact hg ⟨r, hr⟩

/-- The plane property: two whole lines which stay together give stopped traces which run
together. -/
private theorem run_of_passages {E₀ E₁ : PlaneRay} {z w : ℂ} {A B : Passage} (hA : Tame A)
    (hB : Tame B) (eA : A.pos = pos E₀ z) (eB : B.pos = pos E₁ w) (hS : StayTogether A B)
    {S₀ S₁ : ℝ} {c c' : Curve} (h₀ : Stp E₀ S₀ c) (h₁ : Stp E₁ S₁ c') : Run z w c c' := by
  intro e T e' T' he he' s t u₀ v₀ hsu huT htv hvT hp
  obtain ⟨G, hGc, hGm, hGT, hGS, hGe, hGs⟩ := clock he h₀
  obtain ⟨H, hHc, hHm, hHT, hHS, hHe, hHs⟩ := clock he' h₁
  have hsT : s ≤ T := hsu.le.trans huT
  have htT : t ≤ T' := htv.le.trans hvT
  have r₀ : ∀ a b : ℝ, a < b → b ≤ T → pc (pos e z) a b = A.piece (G a) (G b) := by
    intro a b hab hb
    have hsub : Icc a b ⊆ Iic T := fun r hr => hr.2.trans hb
    show _ = pc A.pos (G a) (G b)
    rw [eA]
    refine pc_reparam hab hGc.continuousOn (hGm.mono hsub)
      ((cont_pos h₀ z).mono fun r hr => hr.2.trans (hGS b hb)) fun r hr => ?_
    show E₀.η (G r) + z = e.η r + z
    rw [hGe r (hsub hr)]
  have r₁ : ∀ a b : ℝ, a < b → b ≤ T' → pc (pos e' w) a b = B.piece (H a) (H b) := by
    intro a b hab hb
    have hsub : Icc a b ⊆ Iic T' := fun r hr => hr.2.trans hb
    show _ = pc B.pos (H a) (H b)
    rw [eB]
    refine pc_reparam hab hHc.continuousOn (hHm.mono hsub)
      ((cont_pos h₁ w).mono fun r hr => hr.2.trans (hHS b hb)) fun r hr => ?_
    show E₁.η (H r) + w = e'.η r + w
    rw [hHe r (hsub hr)]
  have hout : A.sameOut B (G s) (H t) :=
    ⟨G u₀, hA.all ▸ mem_univ _, H v₀, hB.all ▸ mem_univ _, hGm hsT huT hsu, hHm htT hvT htv,
      by rw [← r₀ s u₀ hsu huT, ← r₁ t v₀ htv hvT]; exact hp⟩
  obtain ⟨u₁, -, v₁, -, hSu, hsu₁, htv₁, hp₁⟩ :=
    (hS _ _ hout).1 S₀ (hA.all ▸ mem_univ _)
  obtain ⟨-, ψ, hm, hc, hs, -, heq⟩ := match_of_piece hA hB hsu₁ htv₁ hp₁
  have hGsS : G s < S₀ := hGT ▸ hGm hsT self_mem_Iic (hsu.trans_le huT)
  have htS : H t < S₁ := hHT ▸ hHm htT self_mem_Iic (htv.trans_le hvT)
  obtain ⟨y, y', hy1, hy2, hy'1, hy'2, hyu, hyy, hend⟩ : ∃ y y', G s < y ∧ y ≤ S₀ ∧ H t < y' ∧
      y' ≤ S₁ ∧ y ≤ u₁ ∧ ψ y = y' ∧ (y = S₀ ∨ y' = S₁) := by
    by_cases h : ψ S₀ ≤ S₁
    · refine ⟨S₀, ψ S₀, hGsS, le_rfl, ?_, h, hSu, rfl, Or.inl rfl⟩
      exact hs ▸ hm (left_mem_Icc.2 hsu₁.le) ⟨hGsS.le, hSu⟩ hGsS
    · have hIcc : Icc (G s) S₀ ⊆ Icc (G s) u₁ := Icc_subset_Icc_right hSu
      have hmid : S₁ ∈ Ioo (ψ (G s)) (ψ S₀) := ⟨hs ▸ htS, not_le.1 h⟩
      obtain ⟨y, hy, hye⟩ := intermediate_value_Ioo hGsS.le (hc.mono hIcc) hmid
      exact ⟨y, S₁, hy.1, hy.2.le, htS, le_rfl, hy.2.le.trans hSu, hye, Or.inr rfl⟩
  have hsub : Icc (G s) y ⊆ Icc (G s) u₁ := Icc_subset_Icc_right hyu
  have hmatch : Match A B (G s) (H t) y y' :=
    ⟨hy1, ψ, hm.mono hsub, hc.mono hsub, hs, hyy, heq.mono hsub⟩
  obtain ⟨-, hp₂⟩ := piece_of_match hA hB hmatch
  obtain ⟨u, huT', hGu⟩ := hGs y hy2
  obtain ⟨v, hvT', hHv⟩ := hHs y' hy'2
  have hsu' : s < u := (hGm.lt_iff_lt hsT huT').1 (by rw [hGu]; exact hy1)
  have htv' : t < v := (hHm.lt_iff_lt htT hvT').1 (by rw [hHv]; exact hy'1)
  refine ⟨u, v, huT', hvT', hsu', htv', ?_, ?_, ?_⟩
  · rw [r₀ s u hsu' huT', r₁ t v htv' hvT', hGu, hHv]
    exact hp₂
  · have h1 : B.pos y' = A.pos y := hyy ▸ heq ⟨hy1.le, hyu⟩
    rw [eA, eB, ← hGu, ← hHv] at h1
    have h2 : E₁.η (H v) + w = E₀.η (G u) + z := h1
    rw [hHe v hvT', hGe u huT'] at h2
    exact h2.symm
  · rcases hend with h | h
    · exact Or.inl (hGm.injOn huT' self_mem_Iic (by rw [hGu, hGT, h]))
    · exact Or.inr (hHm.injOn hvT' self_mem_Iic (by rw [hHv, hHT, h]))

/-! ### The window -/

/-- A live time is seen by a stopped trace in a window which also contains a given compact set. -/
private theorem stop_facts_with {p : Seed} {V : Window} {γ : Ray} (hrg : Rg p V γ)
    (hfi : Fine V γ) {v : ℝ} (hv : v ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ)
    (hloc : ∀ s ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ,
      LocArc (IGBlueprint.Lib.N25_6Fin.posAt V γ) s)
    {L : Set ℂ} (hL : IsCompact L) (hLc : IsConnected L) (hLV : L ⊆ points V)
    (hmeet : ∀ n, v ≤ Ray.endTime V γ n → ((γ n).trace v ∩ L).Nonempty) :
    ∃ a b, Pr (cw a) (cw b) ∧ insideCompactly (cw b) V ∧ L ⊆ points (cw a) ∧ ∃ T, v < T ∧
      T ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ ∧
      Stp (Ray.stop V (cw a) γ) T ((Ray.stop V (cw a) γ).exitPath (cw a)) ∧
      (Ray.stop V (cw a) γ).η T ∉ points (cw a) ∧
      ∀ q ≤ T, (Ray.stop V (cw a) γ).η q = IGBlueprint.Lib.N25_6Fin.posAt V γ q := by
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hv
  have hKO : (γ n).trace v ⊆ points V := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · have h1 := (hrg.adm n).tendsto
      exact subset_closure.trans (hrg.ex.1 n).1.2.2.2 (hrg.ex.1 n).1.1
    · exact hfi.walks.inside n q (le_trans hq hvn)
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw (((hrg.adm n).compact_trace v).union hL)
    ((connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η v).union (hmeet n hvn) hLc)
    V.isOpen (union_subset hKO hLV)
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure V.isOpen ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 (Or.inl (mem_insert _ _))
  have hPr : Pr (cw a) (cw b) := ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩
  have haV : insideCompactly (cw a) V := ⟨compact_cw a, ha3⟩
  refine ⟨a, b, hPr, ⟨compact_cw b, hb3⟩, subset_union_right.trans ha1, ?_⟩
  obtain ⟨N, hN⟩ := exists_level hrg.ex haV
  have hadm := hrg.adm_stop h0a haV
  set e1 := Ray.stop V (cw a) γ with he1
  have hstop : e1 = (γ N).exitRay (cw a) := hrg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (hrg.adm N).leaves
  have hNout : (γ N).η ((γ N).exitTime (exhauster V N)) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : IGBlueprint.Lib.N22_1Fin.Leaves (cw a) (γ N) :=
    IGBlueprint.Lib.N22_1Fin.leaves_of h0a (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime (cw a) with hT
  have hTe : T ≤ Ray.endTime V γ N :=
    IGBlueprint.Lib.N22_1Fin.exitTime_le h0a (hrg.adm N).tendsto hNout
  have hT1 : e1.exitTime (cw a) = T := by
    rw [hstop]
    exact IGBlueprint.Lib.N22_1Fin.exitTime_congr (IGBlueprint.Lib.N22_1Fin.SamePast.absolute (γ N) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = IGBlueprint.Lib.N25_6Fin.posAt V γ q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (γ N).η (min T q) = _
    rw [min_eq_right hq]
  have hvT : v < T := by
    by_contra hcon
    have h1 : IGBlueprint.Lib.N25_6Fin.posAt V γ T ∈ points (cw a) := by
      rw [hpos T (not_lt.1 hcon)]
      exact ha1 (Or.inl (mem_insert_of_mem _ ⟨T, not_lt.1 hcon, rfl⟩))
    rw [(hfi.walks.read hTe).2] at h1
    exact hNW.1 h1
  refine ⟨T, hvT, ⟨N, hTe⟩, ⟨?_, fun q hq => ?_, ?_⟩, ?_, heη⟩
  · have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  · refine LocArc.shiftBy (hloc q ⟨N, hq.le.trans hTe⟩) 0 ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    rw [heη q' (le_of_lt hq'), add_zero]
  · show e1.prefixTo T = e1.prefixTo (e1.exitTime (cw a))
    rw [hT1]
  · rw [heη T le_rfl, (hfi.walks.read hTe).2]
    exact hNW.1

/-- In a window, a shared stretch of two lines reaches every later time of the first one. -/
private theorem window_reach {U : Window} {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ points U) {p : Seed}
    {γ₀ γ₁ : Ray} (hr₀ : Rg p (around U z₀) γ₀) (hf₀ : Fine (around U z₀) γ₀)
    (hl₀ : ∀ s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₀) γ₀,
      LocArc (IGBlueprint.Lib.N25_6Fin.posAt (around U z₀) γ₀) s)
    (hr₁ : Rg p (around U z₁) γ₁) (hf₁ : Fine (around U z₁) γ₁)
    (hl₁ : ∀ s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₁) γ₁,
      LocArc (IGBlueprint.Lib.N25_6Fin.posAt (around U z₁) γ₁) s)
    (C₀ C₁ : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) → Curve)
    (hC₀ : ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around U z₀) →
      C₀ a b = (Ray.stop (around U z₀) (cw a) γ₀).exitPath (cw a))
    (hC₁ : ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around U z₁) →
      C₁ a b = (Ray.stop (around U z₁) (cw a) γ₁).exitPath (cw a))
    (hrun : ∀ a₀ b₀ a₁ b₁, Pr (cw a₀) (cw b₀) → Pr (cw a₁) (cw b₁) →
      insideCompactly (cw b₀) (around U z₀) → insideCompactly (cw b₁) (around U z₁) →
      Run z₀ z₁ (C₀ a₀ b₀) (C₁ a₁ b₁))
    {A B : Passage} (hA : IsPath A) (hB : IsPath B)
    (hAI : A.I = IGBlueprint.Lib.N25_6Fin.Alive (around U z₀) γ₀)
    (hBI : B.I = IGBlueprint.Lib.N25_6Fin.Alive (around U z₁) γ₁)
    (hAp : ∀ t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₀) γ₀,
      A.pos t = IGBlueprint.Lib.N25_6Fin.posAt (around U z₀) γ₀ t + z₀)
    (hBp : ∀ t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₁) γ₁,
      B.pos t = IGBlueprint.Lib.N25_6Fin.posAt (around U z₁) γ₁ t + z₁)
    {s t : ℝ} (hout : A.sameOut B s t) :
    ∀ T ∈ A.I, ∃ u ∈ A.I, ∃ v ∈ B.I, T ≤ u ∧ s < u ∧ t < v ∧ A.piece s u = B.piece t v := by
  intro T hT
  obtain ⟨u₀, hu₀, v₀, hv₀, hsu, htv, hp⟩ := hout
  have hu₀' : u₀ ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₀) γ₀ := hAI ▸ hu₀
  have hv₀' : v₀ ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₁) γ₁ := hBI ▸ hv₀
  have hmeet : A.pos u₀ = B.pos v₀ :=
    pc_end hsu.le htv.le
      (hA.cont.mono fun r hr => by rw [hAI]; exact low_alive hu₀' hr.2)
      (hB.cont.mono fun r hr => by rw [hBI]; exact low_alive hv₀' hr.2) hp
  have hmax : max T u₀ ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U z₀) γ₀ := by
    rcases max_choice T u₀ with h | h <;> rw [h]
    exacts [hAI ▸ hT, hu₀']
  have hzero : (0 : ℂ) ∈ points (around U z₀) := IGBlueprint.Lib.N25_1Fin.mem_around.2 (by rwa [zero_add])
  obtain ⟨a₀, b₀, p₀, i₀, -, T₀, hvT₀, hT₀, S₀, -, η₀⟩ := stop_facts_with hr₀ hf₀ hmax hl₀
    (L := {0}) isCompact_singleton isConnected_singleton (singleton_subset_iff.2 hzero)
    (fun n _ => ⟨0, mem_insert _ _, rfl⟩)
  have huT₀ : u₀ ≤ T₀ := (le_max_right T u₀).trans hvT₀.le
  obtain ⟨n₀, hn₀, -, hpos₀⟩ := hf₀.at_live hT₀
  set K : Set ℂ := (fun w => w + (z₀ - z₁)) '' (γ₀ n₀).trace T₀ with hK
  have hKc : IsCompact K :=
    ((hr₀.adm n₀).compact_trace T₀).image (continuous_id.add continuous_const)
  have hKn : IsConnected K :=
    (connected_trace (hr₀.adm n₀).tendsto (hr₀.adm n₀).continuous_η T₀).image _
      (continuous_id.add continuous_const).continuousOn
  have hKV : K ⊆ points (around U z₁) := by
    rintro _ ⟨w, hw, rfl⟩
    refine IGBlueprint.Lib.N25_1Fin.mem_around.2 ?_
    have e : w + (z₀ - z₁) + z₁ = w + z₀ := by ring
    rw [e]
    rcases hw with rfl | ⟨q, hq, rfl⟩
    · rwa [zero_add]
    · exact IGBlueprint.Lib.N25_1Fin.mem_around.1 (hf₀.walks.inside n₀ q (le_trans hq hn₀))
  have hmemK : ∀ q ≤ T₀, IGBlueprint.Lib.N25_6Fin.posAt (around U z₀) γ₀ q + (z₀ - z₁) ∈ K :=
    fun q hq => ⟨(γ₀ n₀).η q, mem_insert_of_mem _ ⟨q, hq, rfl⟩, by rw [hpos₀ q hq]⟩
  obtain ⟨a₁, b₁, p₁, i₁, hKa, T₁, hvT₁, hT₁, S₁, N₁, η₁⟩ := stop_facts_with hr₁ hf₁ hv₀' hl₁
    hKc hKn hKV (fun n hn => by
      refine ⟨IGBlueprint.Lib.N25_6Fin.posAt (around U z₁) γ₁ v₀,
        mem_insert_of_mem _ ⟨v₀, le_refl v₀, (hf₁.walks.read hn).2.symm⟩, ?_⟩
      have e : IGBlueprint.Lib.N25_6Fin.posAt (around U z₁) γ₁ v₀ =
          IGBlueprint.Lib.N25_6Fin.posAt (around U z₀) γ₀ u₀ + (z₀ - z₁) := by
        rw [hAp u₀ hu₀', hBp v₀ hv₀'] at hmeet
        linear_combination -hmeet
      rw [e]
      exact hmemK u₀ huT₀)
  have run := hrun a₀ b₀ a₁ b₁ p₀ p₁ i₀ i₁
  rw [hC₀ a₀ b₀ p₀ i₀, hC₁ a₁ b₁ p₁ i₁] at run
  have r₀ : ∀ x y : ℝ, x < y → y ≤ T₀ →
      pc (pos (Ray.stop (around U z₀) (cw a₀) γ₀) z₀) x y = A.piece x y := by
    intro x y hxy hy
    refine pc_congr hxy.le fun r hr => ?_
    have hr' : r ≤ T₀ := hr.2.trans hy
    rw [hAp r (low_alive hT₀ hr')]
    show (Ray.stop (around U z₀) (cw a₀) γ₀).η r + z₀ = _
    rw [η₀ r hr']
  have r₁ : ∀ x y : ℝ, x < y → y ≤ T₁ →
      pc (pos (Ray.stop (around U z₁) (cw a₁) γ₁) z₁) x y = B.piece x y := by
    intro x y hxy hy
    refine pc_congr hxy.le fun r hr => ?_
    have hr' : r ≤ T₁ := hr.2.trans hy
    rw [hBp r (low_alive hT₁ hr')]
    show (Ray.stop (around U z₁) (cw a₁) γ₁).η r + z₁ = _
    rw [η₁ r hr']
  obtain ⟨u, v, huT, hvT, hsu', htv', hp', hpos', hend⟩ :=
    run _ T₀ _ T₁ S₀ S₁ s t u₀ v₀ hsu huT₀ htv hvT₁.le
      (by rw [r₀ s u₀ hsu huT₀, r₁ t v₀ htv hvT₁.le]; exact hp)
  have huu : u = T₀ := by
    rcases hend with h | h
    · exact h
    exfalso
    subst h
    refine N₁ (hKa ?_)
    have e : (Ray.stop (around U z₁) (cw a₁) γ₁).η v =
        IGBlueprint.Lib.N25_6Fin.posAt (around U z₀) γ₀ u + (z₀ - z₁) := by
      have h1 : (Ray.stop (around U z₀) (cw a₀) γ₀).η u + z₀ =
          (Ray.stop (around U z₁) (cw a₁) γ₁).η v + z₁ := hpos'
      rw [η₀ u huT] at h1
      linear_combination -h1
    rw [e]
    exact hmemK u huT
  refine ⟨u, hAI ▸ low_alive hT₀ huT, v, hBI ▸ low_alive hT₁ hvT, ?_, hsu', htv', ?_⟩
  · rw [huu]; exact (le_max_left T u₀).trans hvT₀.le
  · rw [← r₀ s u hsu' huT, ← r₁ t v htv' hvT]; exact hp'

variable {Ω : Type} [MeasurableSpace Ω]

/-- A proper window, two distinct points, any two angles. -/
theorem merged_stay_window (b : Background) (hb : b.U ≠ ⊤) (k : ℝ) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hg : SameField b k P z θ h γ) (hz : z 0 ≠ z 1) :
    ∀ᵐ x ∂P, StayTogether (Passage.ray b.U (z 0) (γ x 0) k (θ 0))
      (Passage.ray b.U (z 1) (γ x 1) k (θ 1)) := by
  obtain ⟨hk, hfit, hP, hh, hs⟩ := hg
  rcases IGBlueprint.Lib.N25_1Fin.bg_cases hfit with ⟨hUt, U, m, rfl, hG, hm, hc⟩ | ⟨-, rfl⟩
  swap
  · exact absurd rfl hb
  have hh' : HasLawOn P h (gffLaw U m) := by
    have h1 : (Background.proper U m).law = gffLaw U m := ite_eq_right hUt
    rwa [h1] at hh
  obtain ⟨hPG, ⟨F, hF⟩, -⟩ := graph28_3 @IGBlueprint.n27_5 @IGBlueprint.n28_2 hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos (good hk)
  -- the plane: whole lines stay together, hence stopped traces run together
  choose S _ hS hSe using fun i : Fin 2 => exists_ray_sample hk hF (θ i) (z i)
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z θ id (fun g i => S i g) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
  have hpl := merged_stay_plane (.plane (sd k).r) rfl k (plaw (sd k)) z θ id (fun g i => S i g)
    hfam hz
  have htame : ∀ i, ∀ᵐ g ∂plaw (sd k), Tame (Passage.ray ⊤ (z i) (S i g) k (θ i)) := fun i =>
    IGBlueprint.Lib.N29_11.ae_tame (b := .plane (sd k).r) hk (fits_plane hk) rfl
      (isProb_plaw (good hk)) ⟨aemeasurable_id, Measure.map_id⟩ (hS i)
  have hrunP : ∀ᵐ g ∂plaw (sd k), ∀ W₀ W₁ : Window,
      Run (z 0) (z 1) ((ray F (θ 0) (z 0) g).exitPath W₀) ((ray F (θ 1) (z 1) g).exitPath W₁) := by
    filter_upwards [hpl, htame 0, htame 1, ae_ray hk hF (θ 0) (z 0), ae_ray hk hF (θ 1) (z 1),
      hSe 0, hSe 1] with g h1 t₀ t₁ n₀ n₁ ⟨j₀, e₀⟩ ⟨j₁, e₁⟩ W₀ W₁
    refine run_of_passages t₀ t₁ ?_ ?_ h1 (stp_of_nice n₀ W₀) (stp_of_nice n₁ W₁)
    · rw [e₀]; exact funext fun t => n₀.pos_eq t
    · rw [e₁]; exact funext fun t => n₁.pos_eq t
  -- the transfer to the field of the window, for countably many pairs of windows
  have hsample : ∀ i, HasLawOn P
      (fun x => (γ x i, moveField (around U (z i)) (z i) (θ i * (sd k).σ) (h x)))
      (maximal (sd k) (around U (z i)) fun w => m (w + z i) + θ i * (sd k).σ) := fun i => by
    have h1 := (hs i).2.2
    dsimp only at h1
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    exact h1
  have h1 : ∀ᵐ x ∂P, ∀ i, _ := ae_all_iff.2 fun i => proper_sample hk hPG
    (IGBlueprint.Lib.N30_2Around.properData_around (θ i * (sd k).σ) hG hUt hc hm (hs i).1)
    (hsample i)
  have h2 : ∀ᵐ g ∂gffLaw U m, ∀ a b : Fin 2 → Finset (ℕ × ℕ), (∀ i, Pr (cw (a i)) (cw (b i))) →
      (∀ i, insideCompactly (cw (b i)) (around U (z i))) →
      let c := fun i => lg hk hPG (cw (a i)) (cw (b i)) (reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) g)))
      Run (z 0) (z 1) (c 0) (c 1) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : (∀ i, Pr (cw (a i)) (cw (b i))) ∧
        ∀ i, insideCompactly (cw (b i)) (around U (z i))
    swap
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hab
    obtain ⟨hPr, hI⟩ := hab
    set O := uw z fun i => cw (b i) with hOdef
    have hO : insideCompactly O U := inside_uw hI
    have hOU : O ≤ U := subset_closure.trans hO.2
    have hne : (points O).Nonempty :=
      ⟨0 + z 0, maps_uw z _ 0 0 ((hPr 0).2.2.2.1.2 (subset_closure (hPr 0).1))⟩
    have key : ∀ᵐ g ∂plaw (sd k), Run (z 0) (z 1)
        (lg hk hPG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ 0 * (sd k).σ) (pf k O g)))
        (lg hk hPG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ 1 * (sd k).σ) (pf k O g))) := by
      filter_upwards [hrunP, ae_plane_local hk hPG hF (θ 0) (z 0),
        ae_plane_local hk hPG hF (θ 1) (z 1)] with g g1 g4 g5
      have e : ∀ i, rd k (cw (b i)) (z i) (θ i * (sd k).σ) (pf k O g) =
          (nf (sd k).r (z i) (θ i * (sd k).σ) g).part (cw (b i)) := fun i => by
        rw [part_nf hr]
        exact rd_pf hk hne le_top le_top (maps_top (z i)) (maps_uw z _ i) g
      rw [e 0, e 1, g4 _ _ (hPr 0), g5 _ _ (hPr 1)]
      exact g1 _ _
    filter_upwards [ae_local hk hG hm hO hne (p := fun H => Run (z 0) (z 1)
        (lg hk hPG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ 0 * (sd k).σ) H))
        (lg hk hPG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ 1 * (sd k).σ) H))) key]
      with g g1 _ _
    have e : ∀ i, rd k (cw (b i)) (z i) (θ i * (sd k).σ) (pf k O g) = reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) g)) :=
      fun i => rd_pf hk hne hOU (subset_closure.trans (hI i).2) around_maps
        (maps_uw z (fun i => cw (b i)) i) g
    rw [e 0, e 1] at g1
    exact g1
  rw [← hh'.2] at h2
  filter_upwards [h1, ae_of_ae_map hh'.1 h2] with x h3 h4
  have hloc : ∀ i, ∀ s ∈ IGBlueprint.Lib.N25_6Fin.Alive (around U (z i)) (γ x i),
      LocArc (IGBlueprint.Lib.N25_6Fin.posAt (around U (z i)) (γ x i)) s := fun i s hs => by
    have hp : IsPath (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0) := (h3 i).2.1.isPath
    refine LocArc.shiftBy (locArc_of (hp.arc s hs)) (-z i) ?_
    filter_upwards [(isOpen_alive (h3 i).2.1.walks).mem_nhds hs] with r hr
    rw [(h3 i).2.1.pos_eq hr, add_neg_cancel_right]
  have hrun : ∀ a₀ b₀ a₁ b₁ : Finset (ℕ × ℕ), Pr (cw a₀) (cw b₀) → Pr (cw a₁) (cw b₁) →
      insideCompactly (cw b₀) (around U (z 0)) → insideCompactly (cw b₁) (around U (z 1)) →
      Run (z 0) (z 1)
        (lg hk hPG (cw a₀) (cw b₀) (reduceField (sd k).r
          (restrictField (cw b₀) (moveField (around U (z 0)) (z 0) (θ 0 * (sd k).σ) (h x)))))
        (lg hk hPG (cw a₁) (cw b₁) (reduceField (sd k).r
          (restrictField (cw b₁) (moveField (around U (z 1)) (z 1) (θ 1 * (sd k).σ) (h x))))) := by
    intro a₀ b₀ a₁ b₁ p₀ p₁ i₀ i₁
    exact h4 ![a₀, a₁] ![b₀, b₁] (fun i => by fin_cases i; exacts [p₀, p₁])
      (fun i => by fin_cases i; exacts [i₀, i₁])
  have hA : IsPath (Passage.ray U (z 0) (γ x 0) k (θ 0)) := (h3 0).2.1.isPath
  have hB : IsPath (Passage.ray U (z 1) (γ x 1) k (θ 1)) := (h3 1).2.1.isPath
  show StayTogether (Passage.ray U (z 0) (γ x 0) k (θ 0)) (Passage.ray U (z 1) (γ x 1) k (θ 1))
  intro s t hout
  have hout' : (Passage.ray U (z 1) (γ x 1) k (θ 1)).sameOut
      (Passage.ray U (z 0) (γ x 0) k (θ 0)) t s := by
    obtain ⟨u, hu, v, hv, hsu, htv, hp⟩ := hout
    exact ⟨v, hv, u, hu, htv, hsu, hp.symm⟩
  refine ⟨window_reach (hs 0).1 (h3 0).1 (h3 0).2.1 (hloc 0) (h3 1).1 (h3 1).2.1 (hloc 1) _ _
    (h3 0).2.2 (h3 1).2.2 hrun hA hB rfl rfl (fun t ht => (h3 0).2.1.pos_eq ht)
    (fun t ht => (h3 1).2.1.pos_eq ht) hout, fun T hT => ?_⟩
  obtain ⟨u, hu, v, hv, hTu, htu, hsv, hp⟩ := window_reach (hs 1).1 (h3 1).1 (h3 1).2.1 (hloc 1)
    (h3 0).1 (h3 0).2.1 (hloc 0) _ _ (h3 1).2.2 (h3 0).2.2
    (fun a₀ b₀ a₁ b₁ p₀ p₁ i₀ i₁ => (hrun a₁ b₁ a₀ b₀ p₁ p₀ i₁ i₀).symm) hB hA rfl rfl
    (fun t ht => (h3 1).2.1.pos_eq ht) (fun t ht => (h3 0).2.1.pos_eq ht) hout' T hT
  exact ⟨v, hv, u, hu, hTu, hsv, htu, hp.symm⟩

end IGBlueprint.PrintedIV
