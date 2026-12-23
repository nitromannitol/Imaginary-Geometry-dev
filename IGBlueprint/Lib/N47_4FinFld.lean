import IGBlueprint.Lib.N47_4FinGud
import IGBlueprint.Lib.N47_4FinLmi
import IGBlueprint.Lib.N47_4FinDns

/-!
# Node 47.4: `FieldStep`, the records of the candidates

`sel_of`: the candidates of a comparison family, with their slits and banks, form a system of records (`Sel`) for the two limiting walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5ZQ (cb)
open IGBlueprint.Lib.N42_1Fin (gc)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {Z : HField → BankPair} {B : Set Candidate} {e : ℕ → Candidate}

/-- Small neighbourhoods of the target. -/
def Vk (k : ℕ) : Set Sph := pt '' Metric.ball (0 : ℂ) (1 / ((k : ℝ) + 1))

theorem vk_open (k : ℕ) : IsOpen (Vk k) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem vk_nhds (k : ℕ) : Vk k ∈ 𝓝 (pt 0) := (vk_open k).mem_nhds ⟨0, Metric.mem_ball_self (by positivity), rfl⟩

theorem vk_anti : Antitone Vk := fun a b hab => image_mono (Metric.ball_subset_ball
  (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)))

theorem vk_small {V : Set Sph} (hV : V ∈ 𝓝 (pt 0)) : ∃ k, Vk k ⊆ V := by
  have h1 : (fun z : ℂ => pt z) ⁻¹' V ∈ 𝓝 (0 : ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hV
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h2 (Metric.ball_subset_ball hk.le hz)

/-- The event that the candidate `j` is good and has its tip in the neighbourhood `k`. -/
def Nk (e : ℕ → Candidate) (K : ℝ) (w : Word) (u : ℂ) (k j : ℕ) : Set HField := {g | Good (e j) K w u g ∧ (e j).tip K w u g ∈ Vk k}

/-- The same event, read from the record. -/
def Dk (e : ℕ → Candidate) (u : ℂ) (k j : ℕ) : Set (Inf × BankPair) := {x | x.2 ∈ Jo u (mk (e j)) ∧ (x.2 .left).run 0 ∈ Vk k}

theorem meas_Dk (hu : u ∈ H) (k j : ℕ) : MeasurableSet (Dk e u k j) :=
  (measurable_snd (meas_Jo hu _)).inter (((N1_1.measurable_run 0).comp ((measurable_pi_apply Side.left).comp measurable_snd)) (vk_open k).measurableSet)

theorem Gut.nk_iff {z : BankPair} {g : HField} (G : Gut K w u z B g) {k j : ℕ} (hj : e j ∈ B) (ha : (e j).available K w g) :
    g ∈ Nk e K w u k j ↔ rho (e j) K w u g ∈ Dk e u k j := by
  have h1 : ((e j).banks K w u g .left).run 0 = (e j).tip K w u g := (G.cnd _ hj ha).rnd.toBnd.start _
  show Good _ _ _ _ _ ∧ _ ↔ _ ∧ ((e j).banks K w u g .left).run 0 ∈ _
  rw [h1]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ha, h.1⟩, h.2⟩⟩

theorem Setup.exists_enum (S : Setup K w u Z B) : ∃ e : ℕ → Candidate, B = range e := by
  have := N7_1F.isProb_word K w
  obtain ⟨g, hg⟩ := S.ahead.exists
  obtain ⟨d, hd, -⟩ := hg _ univ_mem
  exact S.cmp.1.exists_eq_range ⟨d, hd⟩

theorem av_null (S : Setup K w u Z B) {d : Candidate} (hd : d ∈ B) : NullMeasurableSet (Av d K w) (w.field K) := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨C, m1, m2, m3, X, Φ, γ, W, p, hdat, -⟩ := exists_dat (d := d) (show 4 < K by have := S.hK; linarith) S.hw (S.cmp.2.1 d hd)
  exact hdat.mt

theorem rho_aem (S : Setup K w u Z B) {d : Candidate} (hd : d ∈ B) : AEMeasurable (rho d K w u) ((w.field K).restrict (Av d K w)) := by
  obtain ⟨κ, hκ, -⟩ := S.dis d hd
  exact hκ.1

theorem sub_null (S : Setup K w u Z B) (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) {d : Candidate} (hd : d ∈ B) {M : Set ℂ} (hM : IsCompact M) :
    NullMeasurableSet (Av d K w ∩ {g | M ⊆ Ot u (d.banks K w u g)}) (w.field K) := by
  refine (null_pre (av_null S hd) (rho_aem S hd) (D := {x | x.2 ∈ Sub u M}) (measurable_snd (meas_Sub S.hu _))).congr ?_
  filter_upwards [hG] with g G
  exact propext ⟨fun h => ⟨h.1, ((G.cnd d hd h.1).rnd.sub_iff hM).1 h.2⟩, fun h => ⟨h.1, ((G.cnd d hd h.1).rnd.sub_iff hM).2 h.2⟩⟩

/-- **The records of the candidates.** -/
theorem sel_of (hM : MeetStep) (h42 : Open42_2) (S : Setup K w u Z B) (hG : ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g) (he : B = range e) :
    Sel (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean (fun j => Av (e j) K w) (fun j => rho (e j) K w u) (Oc u) (Nk e K w u)
      Z (fun g => Ot u (Z g)) Prod.snd := by
  have hK4 : 4 < K := by have := S.hK; linarith
  have heB : ∀ j, e j ∈ B := fun j => he ▸ mem_range_self j
  have hloc : ∀ j, ∀ D : Set (Inf × BankPair), MeasurableSet D → Loc (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean (Av (e j) K w)
      (rho (e j) K w u) (Oc u) (rho (e j) K w u ⁻¹' D) := fun j D hD =>
    loc_cand hK4 S.hw S.hu (S.cmp.2.1 _ (heB j)) (cnd_ae hM h42 S.hK S.hw S.hu (S.cmp.2.1 _ (heB j))) (S.dis _ (heB j)) hD
  refine ⟨fun k j g h => h.1.1, fun j a b hab g h => ⟨h.1, vk_anti hab h.2⟩, fun k j => ?_, fun j q => ?_, fun k j => ?_, fun j q => ?_, hloc,
    measurable_snd, S.meas, ?_, ?_, ?_, ?_, ?_⟩
  · refine (null_pre (av_null S (heB j)) (rho_aem S (heB j)) (meas_Dk (e := e) S.hu k j)).congr ?_
    filter_upwards [hG] with g G
    exact propext ⟨fun h => (G.nk_iff (heB j) h.1).2 h.2, fun h => ⟨h.1.1, (G.nk_iff (heB j) h.1.1).1 h⟩⟩
  · exact sub_null S hG (heB j) (isCompact_closedBall _ _)
  · refine Loc.congr (hloc j _ (meas_Dk (e := e) S.hu k j)) ?_
    filter_upwards [hG] with g G ha using G.nk_iff (heB j) ha
  · refine Loc.congr (hloc j {x | x.2 ∈ Sub u (cb q)} (measurable_snd (meas_Sub S.hu _))) ?_
    filter_upwards [hG] with g G ha using ((G.cnd _ (heB j) ha).rnd.sub_iff (isCompact_closedBall _ _)).symm
  · filter_upwards [hG] with g G j ha using Ot_open (G.cnd _ (heB j) ha).rnd
  · filter_upwards [hG] with g G k i j hi hj using G.nested (heB i) (heB j) hi.1 hj.1
  · filter_upwards [hG] with g G k j hj using G.sub (heB j) hj.1
  · filter_upwards [hG] with g G k
    obtain ⟨d, hd, h1, h2⟩ := G.late _ (vk_nhds k)
    rw [he] at hd
    obtain ⟨j, rfl⟩ := hd
    exact ⟨j, h1, h2⟩
  · filter_upwards [hG] with g G s hs
    have htip : Tendsto (fun k => (e (s k)).tip K w u g) atTop (𝓝 (pt 0)) := by
      refine tendsto_def.2 fun V hV => ?_
      obtain ⟨k₀, hk₀⟩ := vk_small hV
      filter_upwards [hs, eventually_ge_atTop k₀] with k h1 h2
      exact hk₀ (vk_anti h2 h1.2)
    constructor
    · refine tendsto_pi_nhds.2 fun σ => Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨V, hV, hVε⟩ := N47_3Fin.small_nhd (pt 0) (half_pos hε)
      obtain ⟨N, hN, h3⟩ := G.join V hV
      filter_upwards [hs, htip.eventually_mem hN] with k h1 h2
      have h4 := N47_3Fin.dist_le_of_joined (A := ∅) hVε (X := Z g σ) (Y := (e (s k)).banks K w u g σ) (by
        have := h3 _ (heB _) h1.1.1 h2 σ
        obtain ⟨a, ha, b, hb, h5, h6⟩ := this
        exact ⟨a, ha, b, hb, by rwa [sdiff_empty], h6⟩)
      show dist ((e (s k)).banks K w u g σ) (Z g σ) < ε
      rw [dist_comm]
      exact h4.trans_lt (half_lt_self hε)
    · intro M hM hMc
      obtain ⟨n₀, V, L⟩ := G.lat (d := fun k => e (s k)) (fun k => heB _) (hs.mono fun k h => h.1) htip
      have h1 := L.exh hMc hM
      obtain ⟨n₁, h2⟩ := eventually_atTop.1 h1
      refine eventually_atTop.2 ⟨n₁ + n₀, fun k hk => ?_⟩
      have h3 := h2 (k - n₀) (Nat.le_sub_of_add_le hk)
      rwa [Nat.sub_add_cancel ((Nat.le_add_left _ _).trans hk)] at h3

end IGBlueprint.Lib.N47_4Fin
