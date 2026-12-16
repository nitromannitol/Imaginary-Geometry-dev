import IGBlueprint.Lib.N2_6
import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Supplement.LP3Bessel

/-!
# Node 2.6: the stage law, and the reduction of the core to a collision

* The stage law exists (`isStageLaw_stageLaw`, from `Lib.StageLaw.exists_isStageLaw`).
* Deterministic step: on a path of the integrated evolution with infinite lifetime, if the force
  process of a right mark `x > 0` meets the driver, then `x` is not exposed at that time
  (`not_exposed_of_path`): before the first meeting the gap is a positive solution of the real
  Loewner equation from `x`, and positive solutions are unique, so an exposure would force the
  gap to be positive at the meeting.
* A point that is not exposed at some time is swallowed (`exists_swallows_of_not_exposed`).
* Transfer to the law: the set of driver paths that swallow `x` by an integer time is measurable
  (Leo's `LP3.aliveSet`), so the almost sure statement passes through the image measure.

Node 2.6 then follows from the collision of the rightmost right force process with the driver
on an infinite lifetime (`n2_6_of_contact`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_6

open IGBlueprint InteractingSLE.MartChar.RealFlow

/-! ### The stage law exists -/

theorem isStageLaw_stageLaw {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) :
    IsStageLaw q w (stageLaw q w) :=
  Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq hw)

/-! ### Not exposed somewhere implies swallowed -/

theorem exists_swallows_of_not_exposed (a : Drive) (hW : Continuous a.W) {x : ℝ}
    (hx : a.W 0 < x) {T : ℝ≥0} (hT : ¬ a.exposed x T) (hTl : (T : ℝ≥0∞) ≤ a.life) :
    ∃ t, a.swallows x t := by
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hE := exposed_iff_alive a hW hx
  set S : Set ℝ≥0 := {v | ¬ a.exposed x v} with hSdef
  have hSne : S.Nonempty := ⟨_, hT⟩
  set τ := sInf S with hτ
  have hbelow : ∀ v, v < τ → a.exposed x v := fun v hv => by
    by_contra hnv
    exact absurd (csInf_le (OrderBot.bddBelow S) hnv) (not_le.2 hv)
  have hnot : ¬ a.exposed x τ := by
    intro hτe
    obtain ⟨δ, hδ, hδa⟩ := alive_extend hwc τ.2 ((hE τ).1 hτe)
    have hδe : a.exposed x (τ + δ.toNNReal) := by
      refine (hE _).2 ?_
      rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
      exact hδa
    have hlt : τ < τ + δ.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ)
    obtain ⟨v, hvS, hv⟩ := exists_lt_of_csInf_lt hSne hlt
    exact hvS (exposed_mono a hδe hv.le)
  have h0 : a.exposed x 0 := by
    refine (hE 0).2 (alive_of_forall_lt hwc le_rfl fun s hs => ?_)
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this]
    show a.W (0 : ℝ).toNNReal < x
    rw [Real.toNNReal_zero]
    exact hx
  refine ⟨τ, ?_⟩
  unfold Drive.swallows
  refine ⟨fun h => hnot (h ▸ h0), ?_, hnot, hbelow⟩
  exact le_trans (ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) hT)) hTl

/-! ### A meeting with the driver kills exposure -/

/-- The gap `V - W` read on `ℝ`. -/
def gapF (V W : ℝ≥0 → ℝ) (s : ℝ) : ℝ := V s.toNNReal - W s.toNNReal

theorem not_exposed_of_contact (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} (hx : 0 < x) (hV0 : V 0 = x)
    (hV : ∀ t : ℝ≥0, V t = x + ∫ s in (0 : ℝ)..t, 2 / gapF V a.W s)
    {t₀ : ℝ≥0} (ht₀ : V t₀ = a.W t₀) : ¬ a.exposed x t₀ := by
  have hfc : Continuous (gapF V a.W) :=
    (hVc.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal)
  have hf0 : gapF V a.W 0 = x := by
    show V (0 : ℝ).toNNReal - a.W (0 : ℝ).toNNReal = x
    rw [Real.toNNReal_zero, hV0, hW0, sub_zero]
  set S : Set ℝ≥0 := {t | V t = a.W t} with hS
  have hSc : IsClosed S := isClosed_eq hVc hW
  have hSne : S.Nonempty := ⟨t₀, ht₀⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne (OrderBot.bddBelow S)
  have hτt : τ ≤ t₀ := csInf_le (OrderBot.bddBelow S) ht₀
  have hτ0 : (τ : ℝ) ≠ 0 := by
    intro h
    have h' : τ = 0 := NNReal.coe_eq_zero.1 h
    have h1 : V 0 = a.W 0 := by
      have := hτS
      rw [h'] at this
      exact this
    rw [hV0, hW0] at h1
    linarith
  have hpos : ∀ s : ℝ, 0 ≤ s → s < τ → 0 < gapF V a.W s := by
    intro s hs hsτ
    by_contra hle
    push_neg at hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs hfc.continuousOn
      ⟨hle, by rw [hf0]; exact hx.le⟩
    have hrS : r.toNNReal ∈ S := sub_eq_zero.1 hr0
    have h2 : (τ : ℝ) ≤ (r.toNNReal : ℝ) :=
      NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) hrS)
    rw [Real.coe_toNNReal _ hr.1] at h2
    linarith [hr.2]
  have hsol : ∀ v : ℝ, 0 ≤ v → v < τ → IsPosSol a.realDriver x v (gapF V a.W) := by
    intro v _ hvτ
    refine ⟨hfc.continuousOn, fun s hs => ⟨hpos s hs.1 (hs.2.trans_lt hvτ), ?_⟩⟩
    have := hV s.toNNReal
    rw [Real.coe_toNNReal _ hs.1] at this
    show V s.toNNReal - a.W s.toNNReal = x - a.W s.toNNReal + ∫ r in (0 : ℝ)..s, 2 / gapF V a.W r
    rw [this]
    ring
  intro hEx
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hA : Alive a.realDriver x τ :=
    (exposed_iff_alive a hW (by rw [hW0]; exact hx) τ).1 (exposed_mono a hEx hτt)
  obtain ⟨Y, hY⟩ := hA
  have heq : EqOn Y (gapF V a.W) (Ico 0 τ) := fun s hs =>
    isPosSol_unique hwc (hY.mono hs.2.le) (hsol s hs.1 hs.2) hs.1 ⟨hs.1, le_rfl⟩
  have hτpos : (0 : ℝ) < τ := lt_of_le_of_ne τ.2 (Ne.symm hτ0)
  have heq' : EqOn Y (gapF V a.W) (Icc 0 τ) :=
    heq.of_subset_closure hY.1 hfc.continuousOn Ico_subset_Icc_self
      (fun z hz => by rw [closure_Ico hτpos.ne]; exact hz)
  have h1 : 0 < Y (τ : ℝ) := (hY.2 (τ : ℝ) ⟨τ.2, le_rfl⟩).1
  have h3 : Y (τ : ℝ) = gapF V a.W (τ : ℝ) := heq' ⟨τ.2, le_rfl⟩
  have h2 : gapF V a.W (τ : ℝ) = 0 := by
    show V (τ : ℝ).toNNReal - a.W (τ : ℝ).toNNReal = 0
    rw [Real.toNNReal_coe]
    exact sub_eq_zero.2 hτS
  rw [h3, h2] at h1
  exact lt_irrefl _ h1

theorem not_exposed_of_path {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hl : a.life = ⊤) (i : Fin w.right.length) (hx : 0 < w.xR i) {t₀ : ℝ≥0}
    (ht₀ : a.V .right i t₀ = a.W t₀) : ¬ a.exposed (w.xR i) t₀ := by
  obtain ⟨hw0, -, hvR0, hwc, -, hvRc, -, -, -, -, -, -, -, -, hvReq, -⟩ := hp
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} = univ := by
    rw [hl]
    exact eq_univ_of_forall fun t => ENNReal.coe_lt_top
  rw [huniv] at hwc hvRc
  exact not_exposed_of_contact a (continuousOn_univ.1 hwc) hw0 (continuousOn_univ.1 (hvRc i)) hx
    (hvR0 i) (fun t => hvReq t (by rw [hl]; exact ENNReal.coe_lt_top) i) ht₀

/-! ### A measurable swallow set -/

/-- Driver paths that swallow `x` by some integer time. -/
def swal (x : ℝ) (hx : 0 < x) : Set (ℝ≥0 → ℝ) :=
  ⋃ n : ℕ, (InteractingSLE.LP.LP3.aliveSet 1 x hx (n : ℝ≥0))ᶜ

theorem measurableSet_swal (x : ℝ) (hx : 0 < x) : MeasurableSet (swal x hx) :=
  MeasurableSet.iUnion fun _ => (InteractingSLE.LP.LP3.measurableSet_aliveSet _ _ _ _).compl

theorem mem_swal_iff (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} (hx : 0 < x) :
    a.W ∈ swal x hx ↔ ∃ n : ℕ, ¬ a.exposed x (n : ℝ≥0) := by
  have hd : InteractingSLE.LP.LP3.pathDrive 1 a.W = a.realDriver := funext fun s => one_mul _
  simp only [swal, mem_iUnion, mem_compl_iff, InteractingSLE.LP.LP3.mem_aliveSet_iff hW hW0, hd]
  rfl

/-! ### The core from the collision, and node 2.6 -/

theorem core_of_contact {q : ℝ} {w : Word} (hS : IsStageLaw q w (stageLaw q w))
    {i : Fin w.right.length} (hx : 0 < w.xR i)
    (hcontact : ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
      ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → ∃ t, (X ω).V .right i t = (X ω).W t) :
    ∀ᵐ a ∂stageLaw q w, a.life = ⊤ → w.xR i ≠ 0 → ∃ t, a.toDrive.swallows (w.xR i) t := by
  have hD : Measurable fun a : Stage => a.toDrive := measurable_fst.comp measurable_stageObs
  have hLm : Measurable fun a : Stage => a.life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_driveObs.comp hD)))
  have hWm : Measurable fun a : Stage => a.W := measurable_fst.comp (measurable_driveObs.comp hD)
  have hM : MeasurableSet {a : Stage | a.life = ⊤ → a.W ∈ swal (w.xR i) hx} :=
    (hLm (measurableSet_singleton ⊤)).imp (hWm (measurableSet_swal _ hx))
  have h1 : ∀ᵐ a ∂stageLaw q w, a.life = ⊤ → a.W ∈ swal (w.xR i) hx := by
    obtain ⟨e, X, hR, hlaw⟩ := id hS
    rw [← hlaw.2]
    refine (ae_map_iff hlaw.1 hM).2 ?_
    have hc0 := hcontact e X hR
    obtain ⟨-, ⟨F, B, hEv⟩, hfg⟩ := hR
    obtain ⟨-, hevo⟩ := hEv
    filter_upwards [hevo.2.2.2.2, hc0, hfg] with ω hp hc hfg'
    intro hl
    obtain ⟨t₀, ht₀⟩ := hc hl
    have hne := not_exposed_of_path (a := (X ω).toDrive) hp hl i hx ht₀
    refine (mem_swal_iff (X ω).toDrive hfg'.1.1 hp.1 hx).2 ⟨⌈(t₀ : ℝ)⌉₊, fun hE => hne ?_⟩
    refine exposed_mono _ hE ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact Nat.le_ceil _
  filter_upwards [h1, ae_good hS] with a ha hG
  intro hl hx0
  have hWc : Continuous a.W := (of_decide_eq_true hG.1).1
  obtain ⟨n, hn⟩ := (mem_swal_iff a.toDrive hWc hG.2 hx).1 (ha hl)
  refine exists_swallows_of_not_exposed a.toDrive hWc ?_ hn (by rw [hl]; exact le_top)
  show a.W 0 < w.xR i
  rw [hG.2]
  exact hx

/-- **Node 2.6 from the collision of the rightmost right force process with the driver.** -/
theorem n2_6_of_contact (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready) (x : ℝ)
    (hx : IsGreatest (w.sites .right) x)
    (hcontact : ∀ i : Fin w.right.length, w.xR i = x → 0 < x →
      ∀ (e : Experiment) (X : e.space → Stage), Runs q w e.law X →
        ∀ᵐ ω ∂e.law, (X ω).life = ⊤ → ∃ t, (X ω).V .right i t = (X ω).W t) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  have hS := isStageLaw_stageLaw hq hw.1
  by_cases hx0 : x = 0
  · exact Filter.Eventually.of_forall fun _ => Or.inl hx0
  have hxpos : 0 < x := lt_of_le_of_ne (sites_right_nonneg hw.1 hx.1) (Ne.symm hx0)
  obtain ⟨b, hb⟩ := hx.1
  have hb' : (x, b) ∈ w.right := hb
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
  have hxi : w.xR i = x := by
    show (w.right.get i).1 = x
    rw [hi]
  have hcore := core_of_contact hS (i := i) (by rw [hxi]; exact hxpos)
    (hcontact i hxi hxpos)
  rw [hxi] at hcore
  exact n2_6_reduced q w hw x hx hS hcore

end IGBlueprint.Lib.N2_6
