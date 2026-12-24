import IGBlueprint.Lib.N11_4SchPar
import IGBlueprint.Lib.N11_4ScaRoot
import IGBlueprint.Lib.N11_4ShcDed
import IGBlueprint.Lib.N11_4ShcDwn

/-!
# Node 11.4: `BedStep`

`ae_goes`: almost every first walk stays on the wall as long as the values are negative. `bedStep`: for the first walk every pair is good; for the second
walk the good pairs are those of `CarryStep` (`GoodN`) for which the first walk stays on the wall where the values are negative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Shc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sge (GoodB thr back remF inp middle_free side_eq back_map)
open IGBlueprint.Lib.N11_4Sda (pch Beside)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdg (BedOf sd)
open IGBlueprint.Lib.N11_4Sdm (rdg)
open IGBlueprint.Lib.N11_4Sch (Site Large Bd fp BedStep)
open IGBlueprint.Lib.N11_4Sgl (Nice ae_nice)
open IGBlueprint.Lib.N11_4Sca (GoodN meas_GoodN down_law fin_walks beside_of val_bound side_len side_bound bdd₂)
open IGBlueprint.Lib.N10_7Fin (exists_disk)
open IGBlueprint.Lib.N12_2Fin (bp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {A : Scheme} {Φ : Strand A} {k : ℝ} {s : Side} {u : Wall} {x y : Curve}

/-! ### Almost every first walk -/

/-- The first walk of a nice pass stays on the wall. -/
theorem goes_of (hk : ordinary k) (hu : u.valid) (hx : Middle x) {h : HField} (hv : (u.inSide (incident x s.sign)).valid)
    (hN : Nice k s (u.inSide (incident x s.sign)) h) (hg : (upPass k s (u.inSide (incident x s.sign)) h).good) :
    Goes s u ((upPass k s (u.inSide (incident x s.sign)) h).arc.map (incident x s.sign).chart) := by
  obtain ⟨T, hT, hw⟩ := exists_disk hx s
  set p := upPass k s (u.inSide (incident x s.sign)) h with hp
  have hsub : p.arc.trace ⊆ closure half := hg.2.1.2.2
  have ht : (p.arc.map (incident x s.sign).chart).trace = (incident x s.sign).chart '' p.arc.trace := N19_2.trace_map_eq hsub hT.cht.cont
  intro r r' h0 h1 hneg hr
  rw [ht] at hr ⊢
  have T0 : ∀ {z : ℝ}, 0 < z → 0 < T z := fun {z} hz => by rw [← hT.t0]; exact T.lt_iff_lt.2 hz
  have b : ∀ {z : ℝ}, 0 < z → (incident x s.sign).chart (bp s (T z)) = bp s z := fun {z} hz => hT.bank z hz.le
  obtain ⟨q, hq, e⟩ := hr
  have e1 : q = bp s (T r) := hT.cht.inj (hsub hq) (realPt_mem _) (e.trans (b h0).symm)
  subst e1
  refine ⟨bp s (T r'), ?_, b (h0.trans_le h1)⟩
  refine follow (p := p) hk hv hN.fit hN.dead (T0 h0) (T.le_iff_le.2 h1) (fun z hz => ?_) hq
  show (u.inSide (incident x s.sign)).val z < 0
  rw [hw u hu, show z = T (T.symm z) from (T.apply_symm_apply z).symm, N8_1Fin.mvU_val]
  exact hneg _ ⟨(T.le_symm_apply).2 hz.1, (T.symm_apply_le).2 hz.2⟩

theorem ae_goes (hk : ordinary k) (hu : u.valid) (hx : Middle x) : ∀ᵐ y ∂(bufferedWalks k s u x).map Prod.fst, Goes s u y := by
  have fx := middle_free hx s
  have hv := inSide_valid_of_free hu fx.1 fx.2.1 fx.2.2
  obtain ⟨haem, hbuf⟩ := bufferedWalks_eq_map hk hu (N11_4Sge.h73 hk) fx.1 fx.2.1 fx.2.2
  obtain ⟨S, hP, hgood, -⟩ := N11_4Sge.h73 hk s _ hv
  refine (ae_map_iff measurable_fst.aemeasurable (meas_goes s u)).2 ?_
  rw [hbuf]
  refine (ae_map_iff haem (measurable_fst (meas_goes s u))).2 ?_
  filter_upwards [hgood, ae_nice (t := s) hk hv] with h hg hN
  exact goes_of hk hu hx hv hN hg.1

/-! ### The readings -/

/-- **The first walk.** -/
theorem bd_up (hp : Φ.p.valid) (hi : Φ.i = true) (hx : Middle x) {w : Wall} {φ : SphereMap} (hB : BedOf Φ x y w φ) {n : ℕ} {B : ℝ}
    (hn : Φ.u.steps.length ≤ n) (hb : ∀ r, |Φ.u.val r| ≤ B) : Bd Φ w φ n B x y := by
  obtain ⟨T, hT, hw⟩ := exists_disk hx Φ.s
  have hu : Φ.u.valid := hp.1 Φ.s
  obtain ⟨rfl, rfl⟩ := hB.up hi
  refine ⟨hB, ⟨(side_len _ _).trans_le hn, fun r _ => side_bound hu hx _ hb r⟩, fun r hr _ => ?_⟩
  have h0 : 0 < T.symm r := by
    refine lt_of_le_of_ne (hT.of hr.le).1 fun h2 => ?_
    have := T.apply_symm_apply r
    rw [← h2, hT.t0] at this
    exact hr.ne this
  have e : fp (sd Φ) (pch Φ.s x) r = bp Φ.s (T.symm r) := by
    rw [show sd Φ = Φ.s by unfold sd; rw [hi]; rfl]; exact (hT.of hr.le).2
  unfold rdg
  rw [ite_eq_left hi, e, val_bp h0, hw _ hu, ← N8_1Fin.mvU_val T Φ.u (T.symm r), T.apply_symm_apply]
  ring

/-- **The second walk.** -/
theorem bd_down (hp : Φ.p.valid) (hi : Φ.i = false) (hx : Middle x) {w : Wall} {φ : SphereMap} (hB : BedOf Φ x y w φ) {n : ℕ} {B : ℝ}
    (hG : (x, y) ∈ GoodN Φ.s Φ.u n) (hS : Goes Φ.s Φ.u y) (h0 : 0 ≤ B) (hb : ∀ r, |Φ.u.val r| ≤ B) : Bd Φ w φ n B x y := by
  have hu : Φ.u.valid := hp.1 Φ.s
  have hn : ¬ Φ.i = true := by rw [hi]; exact Bool.false_ne_true
  have fx := middle_free hx Φ.s
  obtain ⟨g1, -, -, g4, g5⟩ := hG
  obtain ⟨a, v, B₁, rfl, rfl⟩ := hB.down hi
  have B₂ := beside_of hu fx g1
  have ea : back Φ.s (x, y) = a := by
    have := back_map (a := a) fx B₁.chord B₁.simple
    rwa [show a.map (incident x Φ.s.sign).chart = y from B₁.map] at this
  rw [ea] at B₂
  have ev : v = remCode Φ.s (inp Φ.s Φ.u (x, y)) := N8_1Fin.wall_ext B₁.valid B₂.valid B₁.steps B₂.steps fun r hr => val_eq_of_ae B₁.wall B₂.wall hr
  replace g4 : v.steps.length ≤ n := by rw [ev]; exact g4
  replace g5 : ∀ r, 0 ≤ r → v.val r ≤ 0 := by rw [ev]; exact g5
  refine ⟨hB, bdd₂ hp hx B₁ h0 hb g4, fun r hr hm => ?_⟩
  have h1 := read_down hu hx B₁ hS g5 hr fun m hm' e => by
    obtain ⟨i, hi⟩ := List.get_of_mem hm'
    exact hm i (by rw [← e, ← hi]; rfl)
  rw [h1]
  have e : fp (sd Φ) (pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) r = thA Φ.s x a (bp Φ.s.opp r) := by
    rw [show sd Φ = Φ.s.opp by unfold sd; rw [hi]; rfl]; rfl
  unfold rdg
  rw [ite_eq_right hn, e]
  split_ifs <;> ring

/-! ### The step -/

/-- **`BedStep` holds**, for both walks. -/
theorem bedStep (i : Bool) (k : ℝ) (p : Profile) : BedStep i k p := by
  intro hk hp h1
  choose b b0 hb using fun s => val_bound (p.wall s)
  have le_b : ∀ s, b s ≤ b .left + b .right := fun s => by cases s <;> linarith [b0 .left, b0 .right]
  set N : ℕ := 4 * ((p.wall .left).steps.length + (p.wall .right).steps.length) + 4 with hN
  have le_N : ∀ s, 4 * (p.wall s).steps.length + 4 ≤ N := fun s => by cases s <;> omega
  refine ⟨N, b .left + b .right, fun _ _ _ => Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ _ => ?_⟩⟩
  have hB : ∀ r, |(p.wall s).val r| ≤ b .left + b .right := fun r => (hb s r).trans (le_b s)
  cases i
  · have mG : MeasurableSet {q : Curve × Curve | q ∈ GoodN s (p.wall s) N ∧ Goes s (p.wall s) q.2} :=
      (meas_GoodN s _ _).inter (measurable_snd (meas_goes s _))
    refine ⟨_, mG.ana, fun x hx => ?_, fun x y w φ hG hx _ _ hbed => ?_⟩
    · have se : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := side_eq (Φ := ⟨k, p, L, false, s, C, D, J₀, J₁, D₀, D₁⟩) h1 x
      have hf := fin_walks hk (hp.1 s) (middle_free hx.1 s)
      unfold Strand.pre firstLaw
      rw [ite_eq_right Bool.false_ne_true]
      simp only [se]
      filter_upwards [ae_restrict_of_ae (down_law hk (hp.1 s) (middle_free hx.1 s)), ae_restrict_of_ae (ae_goes hk (hp.1 s) hx.1)] with y h2 h3
      obtain ⟨g1, g2, g3, g4, g5⟩ := h2.1
      exact ⟨⟨g1, g2, g3, g4.trans (le_N s), g5⟩, h3⟩
    · exact bd_down (Φ := ⟨k, p, L, false, s, C, D, J₀, J₁, D₀, D₁⟩) hp rfl hx.1 hbed hG.1 hG.2 (add_nonneg (b0 _) (b0 _)) hB
  · refine ⟨univ, MeasurableSet.univ.ana, fun x _ => Eventually.of_forall fun y => trivial, fun x y w φ _ hx _ _ hbed => ?_⟩
    exact bd_up (Φ := ⟨k, p, L, true, s, C, D, J₀, J₁, D₀, D₁⟩) hp rfl hx.1 hbed ((by omega : (p.wall s).steps.length ≤ 4 * (p.wall s).steps.length + 4).trans (le_N s)) hB

end IGBlueprint.Lib.N11_4Shc

end
