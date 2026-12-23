import IGBlueprint.Lib.N72_8FinTlmWal
import IGBlueprint.Lib.N72_8FinTlmFib
import IGBlueprint.Lib.N72_8FinTlmBnk
import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N72_8FinLnr
import IGBlueprint.Lib.N72_8FinKnw
import IGBlueprint.Lib.N72_7FinOldA

/-!
# Node 72.8: `LandMark`

No real landing of a bank before the seam is at a mark. `landMark_of`: from `N72_4Fin.Merge` and the inputs of 72.3. `landMark`: from the ground inputs of 72.4.

The proof: the marks are countable, so one mark `z` is fixed. A landing at `z` is a contact of the wall with the point `y` of the line which the embedding takes to `z`. The embedding, so also `y`,
is known from the past, and given the past the pair after the collision has the law `one`; for this law no wall visits `y` (`wall_miss`). In the fibre of the past the event "the whole bank visits
`z`" is therefore a null set (`bank_wall`); it is measurable, so `null_back` leads back to the space. The closing point is a mark like the others.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tlm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_4Fin (Merge fut one Fut gap)
open IGBlueprint.Lib.N72_7Fin (Cur seam)

variable {p : ConeProfile} {S : WalkTests} {x x₀ : DiskPair}

/-- **The marks are countable.** -/
theorem marks_countable (p : ConeProfile) : {z : ℝ | p.realMark z}.Countable := by
  have hs : ∀ s, (p.word.sites s).Countable := fun s => by
    refine (((p.word.atSide s).finite_toSet.image Prod.fst).subset ?_).countable
    rintro a ⟨b, hb⟩; exact ⟨(a, b), hb, rfl⟩
  have hA : {a : ℝ | a = 0 ∨ a = p.closing ∨ a ∈ p.word.sites .right ∨ a - fullTurn ∈ p.word.sites .left}.Countable := by
    refine (countable_singleton (0 : ℝ)).union ((countable_singleton p.closing).union ((hs .right).union ?_))
    exact (hs .left).preimage (sub_left_injective)
  refine ((countable_singleton (0 : ℝ)).union (countable_iUnion fun j : ℤ => hA.image fun a : ℝ => -1 / (fullTurn * (j + a / fullTurn)))).mono ?_
  rintro z (h | ⟨j, a, ha, h⟩)
  · exact Or.inl h
  · refine Or.inr (mem_iUnion.2 ⟨j, a, ha, ?_⟩)
    have hT : fullTurn ≠ 0 := by unfold fullTurn; positivity
    show -1 / (fullTurn * (j + a / fullTurn)) = z
    rw [← h]; unfold coverLap
    by_cases hz : z = 0
    · simp [hz]
    · field_simp

/-- What is used of one pair. -/
def Nice (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop :=
  x.1.fullFusion (markedWord p) (T p x.1) → Good p x.1 ∧ shape p x (banks p x) ∧ ∃ d, Cur p S x d

theorem ae_nice (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (hp : Fit p) (hS : N72_5Fin.Full (dual p.K) S) : ∀ᵐ x ∂markedLaw p, Nice p S x := by
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp, N72_7Fin.banks_clear h42 hO hR p hp S hS]
    with x h1 h2 h3 hf
  refine ⟨h1 hf, h2.1, ?_⟩
  rcases h3 with ⟨-, d, hd, -⟩ | ⟨a, -⟩
  · exact ⟨d, hd⟩
  · have h4 := hf ⟨0, by simp [markedWord, N72_3Fin.markedWord]⟩
    have h5 : x.1.gap (markedWord p) ⟨0, by simp [markedWord, N72_3Fin.markedWord]⟩ (T p x.1) = fullTurn := a _
    rw [h5] at h4
    have : 0 < fullTurn := by unfold fullTurn; positivity
    exact absurd h4 this.ne'

/-- **In one fibre**: a point `y` right of the lap, which is not on the copy of the lap at the critical weight, is not visited by the bank. -/
theorem fibre_null {J : Measure DiskPair} (hp : Fit p) (h₀ : x₀.1.fullFusion (markedWord p) (T p x₀.1)) (hg₀ : Good p x₀.1) {d₀ : IGBlueprint.ConeCollision} (hd₀ : d₀.record p x₀) {s : Side} {y z : ℝ}
    (hy : 0 < y) (hc : p.c = crit p.K → s = .left → 1 < y) (hz : d₀.embed (realPt y) = realPt z) (hr : ∀ᵐ x ∂J, N72_4Fin.rcd p x = N72_4Fin.rcd p x₀) (hn : ∀ᵐ x ∂J, Nice p S x)
    (hA : ∀ᵐ x ∂J, x.1.fullFusion (markedWord p) (T p x.1) →
      N72_4Fin.Sees (fun u => ∀ d, Fut p u d → ∀ s j t, 1 ≤ j → 0 < gap p s j → t ∈ d.trueVisits s j → d.reading s t ≠ y) (fut p x)) :
    J {x | realPt z ∈ (banks p x s).trace} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hr, hn, hA] with x a1 a2 a3 hm
  obtain ⟨e1, e2, e3⟩ := rcd_eq a1
  have hf := e3 h₀
  obtain ⟨hg, -, d, hd⟩ := a2 hf
  have h1 : d.embed (realPt y) ∈ (banks p x s).trace := by rw [emb_past hg hd.rcd hg₀ hd₀ e1 e2 y, hz]; exact hm
  obtain ⟨τ, hτ, h2⟩ := bank_wall hg hd hy h1
  obtain ⟨j, hj, hgap, hv, hrd⟩ := Lnr.cell_at hp hd hτ h2 (by
    rintro ⟨b1, b2, b3⟩
    have := hc b1 b2
    linarith [b3.2, hd.root.foot.2])
  obtain ⟨v, v1, v2, v3, hv4⟩ := a3 hf
  exact hv4 d (N72_4Fin.fut_of_record hd.rcd hd.root v1 v2 v3) s j τ hj hgap hv hrd

/-- **`LandMark` from `Merge`** and the inputs of 72.3. -/
theorem landMark_of (h42 : N72_2Fin.Open42_2L) (hO : N72_3Fin.OldStep) (hR : N72_3Fin.RootStep) (hM : Merge) : Tsn.LandMark := by
  intro p hp S hS
  obtain ⟨J, hJ, h1⟩ := fibre_past hp
  have hn := ae_nice h42 hO hR hp hS
  have hB : AEMeasurable (banks p) (markedLaw p) := banks_aem hp.1 (N72_3Fin.low hp) ((N72_6Fin.seamed h42 N72_3Fin.used72 hO hR p hp).mono fun x h => h.1)
  have hSc : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have hE : ∀ z s, NullMeasurableSet {x | realPt z ∈ (banks p x s).trace} (markedLaw p) := fun z s =>
    ((measurable_pi_apply s).comp_aemeasurable hB).nullMeasurableSet_preimage (N15_3.measurableSet_mem_trace' (realPt z))
  filter_upwards [h1, ae_of_ae_map hJ.1 (N72_4Fin.fibre_id hJ hn), hn, (ae_ball_iff (marks_countable p)).2 fun z _ => ae_all_iff.2 fun s => null_back hJ (hE z s)]
    with x₀ ⟨a1, a2⟩ a3 a4 a5 hf hs d hd s t ht hr z hz hmk
  obtain ⟨c, hc, e, htc, y, -, hy, -, hcp⟩ := hr
  obtain ⟨hg, -, -⟩ := a4 hf
  obtain ⟨φ, φc, φm, φmap, φrun⟩ := Lst.bank_clock hg hp hs hd hc e
  have hτ := φmap htc
  have eτ : (d.walls s).run (φ t) = realPt y := N72_6Fin.emb_inj hg hd.rcd ((hd.root.walls s).2.2.1.trans hd.root.sub ⟨φ t, Ioo_subset_Icc_self hτ, rfl⟩) (real_cl y)
    ((φrun t (Ioo_subset_Icc_self htc)).trans hy)
  obtain ⟨j, hj, -, hvis, hrd⟩ := Lnr.cell_at hp hd hτ eτ fun h => hcp.2 h
  have hyj := N72_4Fin.Prb.cell hvis
  rw [hrd] at hyj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hy0 : 0 < y := by linarith [hyj.1]
  have hy1 : p.c = crit p.K → s = .left → 1 < y := fun b1 b2 => by
    by_contra h
    have h2 : (j : ℝ) < 2 := by linarith [hyj.1]
    have h3 : j = 1 := by have : j < 2 := by exact_mod_cast h2
                          omega
    rw [h3] at hyj
    push_cast at hyj
    exact hcp.2 ⟨b1, b2, hy0.le, hyj.2.le⟩
  refine a5 z hmk s (fibre_null hp hf hg hd.rcd hy0 hy1 (hy.symm.trans hz) a1 a3 (a2 _ fun w => wall_miss hM hp w y)) ?_
  show realPt z ∈ (banks p x₀ s).trace
  exact ⟨t, Ioo_subset_Icc_self ht, hz⟩

end IGBlueprint.Lib.N72_8Fin.Tlm

namespace IGBlueprint.Lib.N72_8Fin.Tsn

/-- **No real landing is at a mark**, from the ground inputs of 72.4. -/
theorem landMark (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : LandMark := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  exact Tlm.landMark_of (N72_2Fin.legal_of_42 h42)
    (N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep)
    (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep) (Lnr.merge_of hs h2 h3 h4 h25 h35 h42 h46)

end IGBlueprint.Lib.N72_8Fin.Tsn
