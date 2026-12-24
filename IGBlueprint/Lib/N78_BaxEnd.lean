import IGBlueprint.Lib.N78_BaxLen
import IGBlueprint.Lib.N78_BaxLim
import IGBlueprint.Lib.N78_BaxCmp
import IGBlueprint.Lib.N78_BaxBnk
import IGBlueprint.Lib.N78_BdsFin
import IGBlueprint.Lib.N63_9FinVis

/-!
# 78.1, `AuxReads`: the boundary along an auxiliary
-/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology
open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint IGBlueprint.E3 IGBlueprint.E3.RayW N78_Bds N78_Dec
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N24_3Fin (F Hull)

theorem project_ne (l : Lens) (z : ℂ) : l.project z ≠ 0 := Complex.exp_ne_zero _

/-- The clock of a line along its auxiliary. -/
theorem join_part {a b : Curve} (h : a.finish = b.start) {A : Set ℝ} (hA : IsOpen A) (hAd : ∀ t ∈ A, Iic t ⊆ A) {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ A)
    (hc : ContinuousOn ψ A) (hi : ψ '' A = Ioo 0 1) (hv : ∀ s ∈ A, ∀ t ∈ A, s < t → ∃ c ∈ Icc s t, a.run (ψ c) ≠ a.run (ψ s)) :
    (a.join b).run 0 = a.start ∧ ∃ Ψ : ℝ → ℝ, StrictMonoOn Ψ A ∧ ContinuousOn Ψ A ∧ ∀ t ∈ A, Ψ t ∈ Ioo (0:ℝ) 1 ∧ (a.join b).run (Ψ t) = a.run (ψ t) := by
  obtain ⟨φ, hφ, hr⟩ := N63_9Fin.join_clock h
  have hψ : ∀ t ∈ A, ψ t ∈ Ioo (0:ℝ) 1 := fun t ht => hi ▸ mem_image_of_mem _ ht
  have hI : ∀ t ∈ A, ψ t / 2 ∈ Icc (0:ℝ) 1 := fun t ht => ⟨by linarith [(hψ t ht).1], by linarith [(hψ t ht).2]⟩
  have hrun : ∀ t ∈ A, (a.join b).run (φ (ψ t / 2)) = a.run (ψ t) := fun t ht => by
    rw [hr _ (hI t ht), ite_eq_left (by linarith [(hψ t ht).2])]; congr 1; ring
  have h0 : (a.join b).run 0 = a.start := by
    have := hr 0 ⟨le_rfl, zero_le_one⟩
    rw [hφ.zero, ite_eq_left (by norm_num), mul_zero] at this
    exact this
  have hmono : StrictMonoOn (fun t => φ (ψ t / 2)) A := by
    intro s hs t ht hst
    have hle : ∀ c d, c ∈ A → d ∈ A → c ≤ d → φ (ψ c / 2) ≤ φ (ψ d / 2) := fun c d hc hd hcd =>
      hφ.mono (hI c hc) (hI d hd) (by linarith [hm.monotoneOn hc hd hcd])
    refine lt_of_le_of_ne (hle s t hs ht hst.le) fun he => ?_
    obtain ⟨c, hcI, hne⟩ := hv s hs t ht hst
    have hcA : c ∈ A := hAd t ht hcI.2
    refine hne ?_
    rw [← hrun c hcA, ← hrun s hs]
    congr 1
    have he' : φ (ψ s / 2) = φ (ψ t / 2) := he
    exact le_antisymm (he' ▸ hle c t hcA ht hcI.2) (hle s c hs hcA hcI.1)
  refine ⟨h0, fun t => φ (ψ t / 2), hmono, hφ.cont.comp (hc.div_const 2) hI, fun t ht => ⟨⟨?_, ?_⟩, hrun t ht⟩⟩
  · have h1 : t - 1 ∈ A := hAd t ht (mem_Iic.2 (by linarith))
    exact (hφ.maps (hI _ h1)).1.trans_lt (hmono h1 ht (by linarith))
  · obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hA t ht
    have h1 : t + ε / 2 ∈ A := hs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact (hmono ht h1 (by linarith)).trans_le (hφ.maps (hI _ h1)).2

/-- A cutting time after all visits of a point and after the double points. -/
theorem cut_time {a : Curve} (hs : simpleEnd a) {z : Sph} (hz : z ∈ a.trace \ {a.finish}) :
    ∃ τ₁ ∈ Ioo (0:ℝ) 1, z ∉ a.run '' Icc τ₁ 1 ∧ ∀ t ∈ Ico (0:ℝ) τ₁, a.run t ≠ a.run τ₁ := by
  obtain ⟨σ, hσ, hinj, hd⟩ := hs
  obtain ⟨⟨τ₀, h0, rfl⟩, hzf⟩ := hz
  have h1 : τ₀ < 1 := lt_of_le_of_ne h0.2 fun h => hzf (by rw [h]; rfl)
  set τ₁ := max σ ((τ₀ + 1) / 2) with hτ
  have k1 : σ ≤ τ₁ := le_max_left _ _
  have k2 : (τ₀ + 1) / 2 ≤ τ₁ := le_max_right _ _
  have k3 : τ₁ < 1 := max_lt hσ.2 (by linarith)
  refine ⟨τ₁, ⟨hσ.1.trans_le k1, k3⟩, ?_, ?_⟩
  · rintro ⟨t, ht, he⟩
    rcases lt_or_ge τ₀ σ with h | h
    · exact Set.disjoint_left.1 hd ⟨τ₀, ⟨h0.1, h⟩, rfl⟩ ⟨t, ⟨k1.trans ht.1, ht.2⟩, he⟩
    · have := hinj ⟨k1.trans ht.1, ht.2⟩ ⟨h, h0.2⟩ he
      linarith [ht.1]
  · intro t ht he
    rcases lt_or_ge t σ with h | h
    · exact Set.disjoint_left.1 hd ⟨t, ⟨ht.1, h⟩, rfl⟩ ⟨τ₁, ⟨k1, k3.le⟩, he.symm⟩
    · have := hinj ⟨h, ht.2.le.trans k3.le⟩ ⟨k1, k3.le⟩ he
      linarith [ht.2]

theorem reads_of {e : Exp} {m : Curve × Curve} {γ : Ray} {T : ℝ} (hT : T ∈ Alive Wd γ) {j : Bool} {π : ℂ → ℂ} {u : ℂ} {Ψ : ℝ → ℝ}
    (hm : StrictMonoOn Ψ (Alive Wd γ)) (hc : ContinuousOn Ψ (Alive Wd γ))
    (hr : ∀ t ∈ Alive Wd γ, Ψ t ∈ Ioo (0:ℝ) 1 ∧ (Datum.lineOf m j).run (Ψ t) = pt (π (posAt Wd γ t + u))) {θ : ℝ → ℝ} {S S' : Set ℝ}
    (h1 : ContinuousOn θ S) (h2 : StrictMonoOn θ S) (hSS : MapsTo θ S S') (he : ∀ s ∈ S, Datum.edge e m s = pt (π (F (Kt γ T) (cis (θ s)) + u)))
    (h : RdOn γ T S') : Reads e m S := by
  obtain ⟨τ, t1, t2, t3⟩ := h
  have hA : MapsTo τ S' (Alive Wd γ) := fun y hy => N28_2Fin.low_alive hT (t3 y hy).1.le
  refine ⟨j, fun s => Ψ (τ (θ s)), hc.comp (t1.comp h1 hSS) fun s hs => hA (hSS hs), ?_, fun s hs => ?_⟩
  · exact t2.imp (fun q a ha b hb hab => hm (hA (hSS ha)) (hA (hSS hb)) (q (hSS ha) (hSS hb) (h2 ha hb hab)))
      fun q a ha b hb hab => hm (hA (hSS hb)) (hA (hSS ha)) (q (hSS ha) (hSS hb) (h2 ha hb hab))
  · obtain ⟨g1, g2⟩ := hr _ (hA (hSS hs))
    exact ⟨⟨g1.1.le, g1.2⟩, by rw [g2, (t3 _ (hSS hs)).2, he s hs]⟩

theorem bool_ne {i j : Bool} (h : i ≠ j) : i = !j := by revert i j; decide

/-- At a point of a free arc the point is neither the seed nor a double point. -/
theorem free_two {e : Exp} {m : Curve × Curve} (hF : N78_Dec.Fine e m) {j : Bool} {z : Sph} (hzo : z ∉ (Datum.lineOf m (!j)).trace) {A : Set ℝ} {Ψ : ℝ → ℝ}
    (q1 : StrictMonoOn Ψ A) (qI : ∀ t ∈ A, Ψ t ∈ Ioo (0:ℝ) 1) (hz : ∃ i, z ∈ (Datum.lineOf m i).run '' e.arc i) :
    (Datum.lineOf m j).run 0 ≠ z ∧ ∀ s ∈ A, ∀ t ∈ A, s < t → (Datum.lineOf m j).run (Ψ s) = z → (Datum.lineOf m j).run (Ψ t) = z → False := by
  obtain ⟨i, τ, hτ, hτe⟩ := hz
  have hij : i = j := by
    by_contra hne
    have := bool_ne hne
    subst this
    exact hzo ⟨τ, Ioo_subset_Icc_self (hF.arc _ hτ), hτe⟩
  subst hij
  have hon := hF.once i τ hτ
  have mem : ∀ t ∈ Icc (0:ℝ) 1, (Datum.lineOf m i).run t = z → t = τ := fun t ht he => by
    have h1 : t ∈ (Datum.lineOf m i).times ((Datum.lineOf m i).run τ) := ⟨ht, he.trans hτe.symm⟩
    rw [hon] at h1
    exact h1
  refine ⟨fun h => (hF.arc i hτ).1.ne (mem 0 ⟨le_rfl, zero_le_one⟩ h), fun s hs t ht hst h1 h2 => ?_⟩
  exact (q1 hs ht hst).ne ((mem _ (Ioo_subset_Icc_self (qI s hs)) h1).trans (mem _ (Ioo_subset_Icc_self (qI t ht)) h2).symm)

/-- **The boundary along an auxiliary**, for one sample. -/
theorem aux_good {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (hR : ∀ j, RayOk (rayOf γ j)) (j : Bool) (y : ℝ)
    (hy : Datum.edge e (two e x γ) y ∈ (aux e x γ j).trace \ {(aux e x γ j).finish}) : Good e (two e x γ) y := by
  have hF : N78_Dec.Fine e (two e x γ) := fine_of_base (q := (x, γ)) hB
  have hB' := hB
  obtain ⟨-, -, ho, -, hdis, -, hj, -⟩ := hB'
  have hlt := fun j => line_trace hB j
  have hdis' : Disjoint (aux e x γ j).trace (aux e x γ (!j)).trace := by cases j; exacts [hdis, hdis.symm]
  have htail : ∀ i, ((pr x i).part (arrive e x γ i) 1).trace ⊆ x.1.trace ∪ x.2.trace := fun i => by
    obtain ⟨-, -, -, -, -, -, -, hfin, -⟩ := hj i
    have h0 : arrive e x γ i ∈ Icc (0:ℝ) 1 := (N17_2Step.firstTime_spec hfin).1
    rw [N60_4Fin.part_tr _ h0.1 h0.2 le_rfl]
    refine (show _ ⊆ (pr x i).trace from image_mono (Icc_subset_Icc h0.1 le_rfl)).trans ?_
    cases i
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨hl, -, ⟨yL, hland, hfinL⟩, hse, hst, -, -, hfin, hoffx, -⟩ := hj j
  have hLen := lens_ok ho hl
  set l := lensOf e x j with hldef
  set u := chartSeed e x j with hu
  set r := rayOf γ j with hrdef
  have huH : u ∈ H := seed_mem hl
  have eW : around hWin u = Wd := around_height (seed_height hl)
  have hr := hR j
  have hy0 : yL ≠ 0 := by
    have := hland.1
    split_ifs at this
    · exact this.ne'
    · exact this.ne
  have hf' : N28_2Fin.Fine (around hWin u) r := by rw [eW]; exact hr.fine
  set A := Alive Wd r with hAdef
  have hAo : IsOpen A := N28_2Fin.isOpen_alive hr.fine.walks
  have hAd : ∀ t ∈ A, Iic t ⊆ A := fun t ht => N28_2Fin.low_alive ht
  obtain ⟨hs, -, ψ, p1, p2, p3, p4⟩ := aux_clock huH hf' hy0 hland.2 hLen.inj hLen.cont
  rw [eW] at p1 p2 p3 p4
  change (aux e x γ j).start = _ at hs
  change ∀ t ∈ A, (aux e x γ j).run (ψ t) = _ at p4
  set a := aux e x γ j with ha
  set z := Datum.edge e (two e x γ) y with hz
  have hmem : ∀ t ∈ A, posAt Wd r t + u ∈ H := fun t ht => by
    have := hf'.walks.pos_mem (t := t) (by rw [eW]; exact ht)
    rw [eW] at this
    exact N25_6Fin.mem_around_hWin.1 (eW ▸ this)
  -- the clock of the line
  have hjoin : a.finish = ((pr x j).part (arrive e x γ j) 1).start := by
    rw [N1_1J.part_start]; exact (N17_2Step.firstTime_spec hfin).2.symm
  obtain ⟨hl0, Ψ, q1, q2, q3⟩ := join_part hjoin hAo hAd p1 p2 p3 fun s hs t ht hst => by
    obtain ⟨c, hc, hne⟩ := N37_4Fin.pos_moves hr.fine ht hst
    have hcA := hAd t ht hc.2
    refine ⟨c, hc, fun he => hne ?_⟩
    rw [p4 c hcA, p4 s hs] at he
    exact add_right_cancel (hLen.inj (hmem c hcA) (hmem s hs) (OnePoint.coe_injective he))
  have hline : Datum.lineOf (two e x γ) j = a.join ((pr x j).part (arrive e x γ j) 1) := by cases j <;> rfl
  have hline' : ∀ i, Datum.lineOf (two e x γ) i = line e x γ i := fun i => by cases i <;> rfl
  have q4 : ∀ t ∈ A, Ψ t ∈ Ioo (0:ℝ) 1 ∧ (Datum.lineOf (two e x γ) j).run (Ψ t) = pt (l.project (posAt Wd r t + u)) := fun t ht =>
    ⟨(q3 t ht).1, by rw [hline, (q3 t ht).2, p4 t ht]⟩
  -- the cutting time
  obtain ⟨τ₁, hτ₁, hzτ, hfr⟩ := cut_time hse hy
  obtain ⟨T, hT, hTψ⟩ : τ₁ ∈ ψ '' A := p3 ▸ hτ₁
  have hψI : ∀ t ∈ A, ψ t ∈ Ioo (0:ℝ) 1 := fun t ht => p3 ▸ mem_image_of_mem _ ht
  have hfresh : ∀ t < T, posAt Wd r t ≠ posAt Wd r T := fun t ht he => by
    have htA := hAd T hT ht.le
    refine hfr (ψ t) ⟨(hψI t htA).1.le, hTψ ▸ p1 htA hT ht⟩ ?_
    rw [← hTψ, p4 t htA, p4 T hT, he]
  obtain ⟨n, hn, -, hpos⟩ := hr.fine.at_live hT
  have htr : (r n).trace T = Kt r T := by
    unfold PlaneRay.trace Kt
    congr 1
    exact image_congr fun t ht => (hpos t ht).symm
  have hK : Hull (Kt r T) := htr ▸ N24_3Fin.hull_trace (hr.fine.walks.geo n) hn
  have hKH : ∀ k ∈ Kt r T, k + u ∈ H := by
    rintro k (rfl | ⟨t, ht, rfl⟩)
    · rwa [zero_add]
    · exact hmem t (hAd T hT ht)
  have hatr : ∀ k ∈ Kt r T, pt (l.project (k + u)) ∈ a.trace := by
    rintro k (rfl | ⟨t, ht, rfl⟩)
    · rw [zero_add, ← hs]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · have htA := hAd T hT ht
      rw [← p4 t htA]; exact ⟨_, ⟨(hψI t htA).1.le, (hψI t htA).2.le⟩, rfl⟩
  have hsubA : a.trace ⊆ (two e x γ).1.trace ∪ (two e x γ).2.trace := fun q hq => by
    have h1 : q ∈ (line e x γ j).trace := by rw [hlt j]; exact Or.inl hq
    cases j
    · exact Or.inl h1
    · exact Or.inr h1
  -- the rest of the two lines is far from the point
  set M : Set Sph := a.run '' Icc τ₁ 1 ∪ ((line e x γ (!j)).trace ∪ ((pr x j).part (arrive e x γ j) 1).trace) with hM
  have hMc : IsClosed M := by
    refine IsClosed.union ?_ ((N77_4Cht.trace_compact _).union (N77_4Cht.trace_compact _)).isClosed
    exact (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed
  have hzo : z ∉ (line e x γ (!j)).trace := by
    rw [hlt (!j)]
    rintro (h | h)
    · exact Set.disjoint_left.1 hdis' hy.1 h
    · exact Set.disjoint_left.1 hoffx hy (htail _ h)
  have hzM : z ∉ M := by
    rintro (h | h | h)
    · exact hzτ h
    · exact hzo h
    · exact Set.disjoint_left.1 hoffx hy (htail _ h)
  obtain ⟨δ, hδ, hD⟩ := Metric.mem_nhds_iff.1 ((cont_edge hF).continuousAt.preimage_mem_nhds (hMc.isOpen_compl.mem_nhds hzM))
  rw [Real.ball_eq_Ioo] at hD
  have hed : ∀ s ∈ Ioo (y - δ) (y + δ), ∃ k ∈ Kt r T, Datum.edge e (two e x γ) s = pt (l.project (k + u)) := by
    intro s hsI
    have h1 : Datum.edge e (two e x γ) s ∉ M := hD hsI
    have h2 : Datum.edge e (two e x γ) s ∈ (line e x γ j).trace ∪ (line e x γ (!j)).trace := by
      have := edge_mem hF s
      cases j
      · exact this
      · exact this.symm
    have h3 : Datum.edge e (two e x γ) s ∈ a.trace := by
      rcases h2 with h2 | h2
      · rw [hlt j] at h2
        exact h2.resolve_right fun q => h1 (Or.inr (Or.inr q))
      · exact absurd (Or.inr (Or.inl h2)) h1
    obtain ⟨t, ht, he⟩ := h3
    have h4 : t < τ₁ := by
      by_contra h4
      exact h1 (Or.inl ⟨t, ⟨not_lt.1 h4, ht.2⟩, he⟩)
    rcases ht.1.eq_or_lt with h0 | h0
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [← he, ← h0, zero_add, ← hs]; rfl
    · obtain ⟨t', ht', e'⟩ : t ∈ ψ '' A := p3 ▸ ⟨h0, h4.trans hτ₁.2⟩
      refine ⟨posAt Wd r t', Or.inr ⟨t', ?_, rfl⟩, ?_⟩
      · rw [← e', ← hTψ, p1.lt_iff_lt ht' hT] at h4
        exact mem_Iic.2 h4.le
      · rw [← he, ← e', p4 t' ht']
  obtain ⟨ε, hε, θ, t1, t2, t3⟩ := compare hF hK hKH hLen.diff hLen.inj (fun z _ => project_ne l z) (fun k hk => hsubA (hatr k hk)) hδ hed
  have hyI : y ∈ Ioo (y - ε) (y + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨hzF, hFK⟩ := t3 y hyI
  have hk : F (Kt r T) (cis (θ y)) ≠ posAt Wd r T := fun h => hzτ (by
    refine ⟨τ₁, ⟨le_rfl, hτ₁.2.le⟩, ?_⟩
    rw [← hTψ, p4 T hT, ← h]; exact hzF.symm)
  obtain ⟨ε₁, hε₁, b1, b2, b3⟩ := bank_read hr hT hfresh hK hk
  -- a smaller interval of angles
  obtain ⟨ε₂, hε₂, hε₂ε, hθ⟩ : ∃ ε₂ > 0, ε₂ ≤ ε ∧ ∀ s ∈ Ioo (y - ε₂) (y + ε₂), θ s ∈ Ioo (θ y - ε₁) (θ y + ε₁) := by
    have h1 := (t1.continuousAt (Ioo_mem_nhds hyI.1 hyI.2)).preimage_mem_nhds (Ioo_mem_nhds (show θ y - ε₁ < θ y by linarith) (show θ y < θ y + ε₁ by linarith))
    obtain ⟨ε₂, h2, h3⟩ := Metric.mem_nhds_iff.1 h1
    rw [Real.ball_eq_Ioo] at h3
    exact ⟨min ε₂ ε, lt_min h2 hε, min_le_right _ _, fun s hs => h3 ⟨by linarith [hs.1, min_le_left ε₂ ε], by linarith [hs.2, min_le_left ε₂ ε]⟩⟩
  have s0 : Ioo (y - ε₂) (y + ε₂) ⊆ Ioo (y - ε) (y + ε) := Ioo_subset_Ioo (by linarith) (by linarith)
  have s1 : Ioo (y - ε₂) y ⊆ Ioo (y - ε₂) (y + ε₂) := Ioo_subset_Ioo le_rfl (by linarith)
  have s2 : Ioo y (y + ε₂) ⊆ Ioo (y - ε₂) (y + ε₂) := Ioo_subset_Ioo (by linarith) le_rfl
  have rd : ∀ S S' : Set ℝ, S ⊆ Ioo (y - ε₂) (y + ε₂) → MapsTo θ S S' → RdOn r T S' → Reads e (two e x γ) S := fun S S' h1 h2 h3 =>
    reads_of hT q1 q2 q4 (t1.mono (h1.trans s0)) (t2.mono (h1.trans s0)) h2 (fun s hs => (t3 s (s0 (h1 hs))).1) h3
  refine ⟨⟨ε₂, hε₂, rd _ (Ioo (θ y - ε₁) (θ y)) s1 (fun s hs => ⟨(hθ s (s1 hs)).1, t2 (s0 (s1 hs)) hyI hs.2⟩) b1,
    rd _ (Ioo (θ y) (θ y + ε₁)) s2 (fun s hs => ⟨t2 hyI (s0 (s2 hs)) hs.1, (hθ s (s2 hs)).2⟩) b2⟩, ?_⟩
  intro hz2
  obtain ⟨f1, f2⟩ := free_two hF (by rw [hline']; exact hzo) q1 (fun t ht => (q4 t ht).1) hz2
  rcases b3 with b3 | b3 | ⟨s, t, hst, htT, h1, h2⟩
  · exact ⟨ε₂, hε₂, rd _ _ Subset.rfl hθ b3⟩
  · refine absurd ?_ f1
    rw [hline, hl0, hs, hzF, b3, zero_add]
  · have htA := hAd T hT htT.le
    have hsA := hAd t htA hst.le
    exact (f2 s hsA t htA hst (by rw [(q4 s hsA).2, h1]; exact hzF.symm) (by rw [(q4 t htA).2, h2]; exact hzF.symm)).elim

/-- **Part 1 of `boundary_steps`.** -/
theorem auxReads : AuxReads := by
  intro p P hp hP e S
  filter_upwards [ae_rayOk hp hP S] with ω hω hB j y hy
  exact aux_good hB (hω hB) j y hy

end IGBlueprint.Lib.N78_Bax
