import IGBlueprint.Lib.N72_6FinCelRul
import IGBlueprint.Lib.N72_5FinSid
import IGBlueprint.Lib.N66_1FinLaw
import IGBlueprint.Lib.N63_1FinLvt
import IGBlueprint.Lib.N50_2FinImn

/-!
# Node 72.6, the cells: the rule of the walks as a test

`tst K`: the test (`WalkTests` of 72.5) which asks for the rule `WRule` along the end of the long program of a candidate. `full_tst`: it is passed almost surely. The field
of the slit determines the field of the word (`back`), so the statement goes over from the field of the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (slitField)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full bs exists_tl)

variable {k K x : ℝ} {b : Steps} {s : Side} {R A : ℝ → Sph} {κ : ℝ → ℝ} {o : ℝ}

/-- A translation keeps the real line. -/
theorem tr_real {p : Sph} {y : ℝ} : translate (x : ℂ) p = realPt (y + x) ↔ p = realPt y := by
  have h : translate (x : ℂ) (realPt y) = realPt (y + x) := by
    show pt ((y : ℂ) + x) = pt _; push_cast; rfl
  exact ⟨fun e => N5_2L.translate_injective _ (e.trans h.symm), fun e => by rw [e, h]⟩

theorem tr_range {p : Sph} : translate (x : ℂ) p ∈ range realPt ↔ p ∈ range realPt :=
  ⟨fun ⟨y, hy⟩ => ⟨y - x, (tr_real.1 (by rw [sub_add_cancel]; exact hy.symm)).symm⟩, fun ⟨y, hy⟩ => ⟨y + x, (tr_real.2 hy.symm).symm⟩⟩

theorem moved_mem {y : ℝ} : y ∈ (b.moved x).changes ↔ y + x ∈ b.changes := by
  show y ∈ b.changes.image (fun t => t - x) ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, sub_add_cancel]; exact ha, fun h => ⟨_, h, add_sub_cancel_right _ _⟩⟩

/-- **The rule in the coordinate of the walk.** -/
theorem WRule.pull (hκ : Ck κ o) (hr : ∀ᶠ u in 𝓝 o, A (κ u) = translate (x : ℂ) (R u)) (h : WRule k b s A (κ o)) : WRule k (b.moved x) s R o := by
  have hr' : A ∘ κ =ᶠ[𝓝 o] fun u => translate (x : ℂ) (R u) := hr
  have h0 : A (κ o) = translate (x : ℂ) (R o) := hr.self_of_nhds
  refine ⟨fun h1 y hy => ?_, fun h1 y hy => ?_⟩
  · obtain ⟨σ, h2, h3⟩ := h.inside (hκ.rn.1 ((rn_congr hr').2 (h1.mono fun u hu => tr_range.2 hu))) (y + x) (by rw [h0]; exact tr_real.2 hy)
    refine ⟨σ, ?_, fun hn => h3 fun h4 => hn (moved_mem.2 h4)⟩
    refine ((dir_congr hr').1 (hκ.dir.2 h2)).mono fun u hu z hz => ?_
    have := hu (z + x) (tr_real.2 hz)
    rwa [add_sub_add_right_eq_sub] at this
  · refine moved_mem.2 (h.ends (hκ.ends.1 ((ends_congr hr').2 ⟨h1.1.mono fun u hu => tr_range.2 hu, fun h2 => h1.2 (h2.mono fun u hu => tr_range.1 hu)⟩)) _
      (by rw [h0]; exact tr_real.2 hy))

/-! ### The field of the slit determines the field of the word -/

theorem mv_mv (a b : ℝ) (hab : b + a = 0) (h : HField) : moveField hWin (a : ℂ) 0 (moveField hWin (b : ℂ) 0 h) = h := by
  show pullAdd hWin (fun z => z + (a : ℂ)) (fun _ => 0) (pullAdd hWin (fun z => z + (b : ℂ)) (fun _ => 0) h) = h
  rw [(N42_1Fin.conf_shift _).pullAdd_comp (N42_1Fin.conf_shift _) continuousOn_const continuousOn_const]
  conv_rhs => rw [← N42_1Fin.pullAdd_zero h]
  refine N42_1Fin.pullAdd_congr (fun z _ => ?_) (fun z _ => add_zero _) _
  show z + (a : ℂ) + (b : ℂ) = z + ((0 : ℝ) : ℂ)
  rw [← hab]; push_cast; ring

/-- The field of the word from the field of the slit. -/
def back (d : Candidate) (K : ℝ) (h : HField) : HField := signedIn (dual K) (moveField hWin ((-d.x : ℝ) : ℂ) 0 h)

variable {d : Candidate} {v : Word}

theorem slit_back (he : d.e = pole) (h : HField) : slitField d K (back d K h) = h := by
  unfold slitField back
  rw [ite_eq_left he, N63_1Fin.out_in]
  exact mv_mv _ _ (by ring) h

theorem back_slit (he : d.e = pole) (g : HField) : back d K (slitField d K g) = g := by
  unfold slitField back
  rw [ite_eq_left he, mv_mv _ _ (by ring), N66_1Fin.in_out]

theorem meas_back (d : Candidate) (K : ℝ) : Measurable (back d K) := (N66_1Fin.meas_in _).comp (N50_2Fin.meas_mvf _)

theorem back_ae (hK : 0 < K) (hv : N72_2Fin.Ch.Leg d v) (hd : d.valid K v) {P : HField → Prop} (h : ∀ᵐ g ∂v.field K, P g) : ∀ᵐ h ∂(bs d K v).law, P (back d K h) := by
  obtain ⟨h1, h2⟩ := N47_2Fin.slit_law (K := K) hK hv.1.1 d hd.1 hd.2.1
  have e : (bs d K v).law.map (back d K) = v.field K := by
    rw [show (bs d K v).law = (v.field K).map (slitField d K) from h2.symm, Measure.map_map (meas_back d K) h1]
    rw [show back d K ∘ slitField d K = id from funext (back_slit hv.2), Measure.map_id]
  rw [← e] at h
  exact ae_of_ae_map (meas_back d K).aemeasurable h

/-! ### The test -/

/-- What the test asks: the end of the long program has the rule. -/
def Asks (K : ℝ) (b : Steps) (l : BoundaryPlan) (s : Side) (h : HField) : Prop :=
  let C := Outward.result (dual K) b l h
  let W := (C.extendsBy (dual K) s).state.past
  let R := (Outward.result (dual K) b (l ++ [foreverTurn s.θ s]) h).state.past
  C.insideTip → ContinuousOn C.state.chart W.trace → R.run 1 ≠ R.run 0 → ∀ c ∈ Ico (0 : ℝ) 1, R.part c 1 = W.map C.state.chart →
    ∀ o ∈ Ioo c 1, WRule (dual K) b s R.run o

/-- **The test.** -/
def tst (K : ℝ) : WalkTests := fun b u => {h | ∀ (d : Candidate) (v : Word) (s : Side), N72_2Fin.Ch.Leg d v → d.valid K v → bs d K v = b → N72_5Fin.lp d s = u →
  Asks K b d.plan s h}

theorem root_pole (he : d.e = pole) : N47_2Fin.Pie.root d = d.x := by unfold N47_2Fin.Pie.root; exact ite_eq_left he

theorem asks_ae (hK : 4 < K) (hv : N72_2Fin.Ch.Leg d v) (hd : d.valid K v) (s : Side) : ∀ᵐ h ∂(bs d K v).law, Asks K (bs d K v) d.plan s h := by
  obtain ⟨C, hC, hL⟩ := N66_1Fin.exists_leave (N47_2Fin.dual_flowing hK)
  filter_upwards [back_ae (by linarith) hv hd (ae_front hK hC hv hd s)] with h h1 a1 a2 a3 c hc a4 o ho
  have hs : d.slit K v (back d K h) = Outward.result (dual K) (bs d K v) d.plan h := by
    rw [N47_2Fin.slit_eq, slit_back hv.2]; rfl
  have h2 := h1 (by unfold Candidate.available; rw [hs]; exact a1)
  set Q := Outward.result (dual K) (bs d K v) d.plan h with hQ
  set W := (Q.extendsBy (dual K) s).state.past with hW
  set R := (Outward.result (dual K) (bs d K v) (d.plan ++ [foreverTurn s.θ s]) h).state.past with hR
  have hf : d.front K v (back d K h) s = (R.part c 1).map (translate (d.x : ℂ)) := by
    rw [a4, N60_4Fin.map_comp a2 (N5_2.continuous_translate _).continuousOn]
    show ((d.slit K v (back d K h)).extendsBy (dual K) s).state.past.map (d.outward ∘ (d.slit K v (back d K h)).state.chart) = _
    rw [hs, N59_1Fin.outward_eq hd.1 hd.2.1, root_pole hv.2]
  obtain ⟨γ, hγ⟩ := exists_tl hc a3 (N5_2.continuous_translate (d.x : ℂ)).continuousOn (N5_2L.translate_injective _).injOn
  rw [← hf] at hγ
  have hcI : c ∈ Icc c 1 := ⟨le_rfl, hc.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc c 1 := ⟨hc.2.le, le_rfl⟩
  have hoI : o ∈ Icc c 1 := Ioo_subset_Icc_self ho
  have ht : γ o ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← hγ.zero]; exact hγ.mono hcI hoI ho.1, by rw [← hγ.one]; exact hγ.mono hoI h1I ho.2⟩
  have h3 := rule_of_front hK hL (N47_2Fin.outerSteps_valid K v) h2 ht
  have h4 := WRule.pull (ck_of hγ.cont hγ.mono ho) (by filter_upwards [Icc_mem_nhds ho.1 ho.2] with u hu using hγ.run u hu) h3
  have e : bs d K v = (v.outerSteps K).moved d.x := by unfold bs Candidate.profile; rw [ite_eq_left hv.2]
  rw [e]; exact h4

/-- **The test is passed almost surely.** -/
theorem full_tst (hK : 4 < K) : Full (dual K) (tst K) := by
  intro b u _ _ _
  by_cases hr : ∃ (d : Candidate) (v : Word) (s : Side), N72_2Fin.Ch.Leg d v ∧ d.valid K v ∧ bs d K v = b ∧ N72_5Fin.lp d s = u
  · obtain ⟨d, v, s, hv, hd, rfl, rfl⟩ := hr
    filter_upwards [asks_ae hK hv hd s] with h h1 d' v' s' _ _ _ e
    obtain ⟨e1, e2⟩ := List.append_inj' (show d'.plan ++ [foreverTurn s'.θ s'] = d.plan ++ [foreverTurn s.θ s] from e) rfl
    have e3 : s' = s := congrArg BoundaryTurn.atTie (List.singleton_injective e2)
    rw [e1, e3]; exact h1
  · exact Eventually.of_forall fun h d v s h1 h2 h3 h4 => absurd ⟨d, v, s, h1, h2, h3, h4⟩ hr

end IGBlueprint.Lib.N72_6Fin.Cel
