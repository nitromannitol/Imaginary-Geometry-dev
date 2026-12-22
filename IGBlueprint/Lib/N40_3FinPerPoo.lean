import IGBlueprint.Lib.N40_3FinRecLaw
import IGBlueprint.Lib.N28_2FinPerTop
import IGBlueprint.Lib.N28_2P9
import IGBlueprint.Lib.N27_5FinOrd

/-!
# Node 40.3: ordinary rays on the labelled discs with all landings

`Pool`: a field on a window with one ordinary ray for every angle of a list and every rational seed; every two different rays
have the landing property `PairLand`. `ae_pool`: almost surely the field of the cone has on every labelled disc an extension
to a larger disc with such rays.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (exists_family ordinary_precomp)

variable {k : ℝ}

/-- Ordinary rays from all rational seeds with the angles `A`, and their landings. -/
def Pool (hk : flowing k) (hG : PlaneGraph (sd k)) (𝒩 : Set Nest) (A : ℕ → ℝ) {V : Window} (f : Fld V)
    (γ : ℕ → ℕ → Ray) : Prop :=
  (∀ a j, rs j ∈ points V → Pd hk hG (A a) (rs j) f (γ a j)) ∧
    ∀ a j a' j', rs j ∈ points V → rs j' ∈ points V → (a, j) ≠ (a', j') →
      PairLand 𝒩 k f (Passage.ray V (rs j) (γ a j) k (A a)) (Passage.ray V (rs j') (γ a' j') k (A a'))

theorem ae_pool_disc (hk : flowing k) (hG : PlaneGraph (sd k)) {𝒩 : Set Nest} (h𝒩 : 𝒩.Countable)
    (hN : ∀ N ∈ 𝒩, N.valid) (A : ℕ → ℝ) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V))
    (hcpt : IsCompact (closure (points V))) : ∀ᵐ f ∂gffLaw V 0, ∃ γ, Pool hk hG 𝒩 A f γ := by
  classical
  obtain ⟨z₀, hz₀⟩ := hVc.nonempty
  let z : ℕ → ℂ := fun n => if rs n.unpair.2 ∈ points V then rs n.unpair.2 else z₀
  have hz : ∀ n, z n ∈ points V := fun n => by
    show (if _ then _ else _) ∈ _
    split_ifs with h
    · exact h
    · exact hz₀
  let φ : ℕ → ℝ := fun n => A n.unpair.1
  obtain ⟨Λ, hΛ, hΛi⟩ := exists_family hk hV hVt hVc z hz φ
  have hprob : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlaw : Λ.map Prod.fst = (Background.proper V 0).law := hΛ.2.2.2.1.2
  have hlaw' : Λ.map Prod.fst = gffLaw V 0 := hlaw.trans (ite_eq_right hVt)
  have a1 : ∀ᵐ y ∂Λ, ∀ n, Pd hk hG (φ n) (z n) (y.1 : Fld V) (raysOf y n) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := typical_hb hk hG V (z n) (φ n) (hz n) hV hVc
    have h0 := hΛi n
    rw [show (fun u : ℂ => (0 : ℂ → ℝ) (u + z n) + φ n * (Seed.flow k 0 0).σ) = fun _ => φ n * chi k from
      funext fun u => zero_add _] at h0
    rw [← h0] at h1
    have h2 : ∀ᵐ y ∂Λ, (raysOf y n, moveField (around V (z n)) (z n) (φ n * chi k) y.1) ∈ hb hk hG V (z n) (φ n) := by
      refine ae_of_ae_map (f := fun y : Std V => (raysOf y n, moveField (around V (z n)) (z n) (φ n * chi k) y.1)) ?_ h1
      exact (((measurable_pi_iff.1 measurable_raysOf n)).prodMk
        ((measurable_moveField around_maps).comp measurable_fst)).aemeasurable
    filter_upwards [h2] with e he
    obtain ⟨b1, b2, b3⟩ := he hcpt
    exact ⟨b1, b2, b3⟩
  have a2 : ∀ᵐ y ∂Λ, ∀ n m, n ≠ m → PairLand 𝒩 k (y.1 : Fld V) (Passage.ray V (z n) (raysOf y n) k (φ n))
      (Passage.ray V (z m) (raysOf y m) k (φ m)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : n = m
    · exact ae_of_all _ fun _ h => absurd hnm h
    have h1 := ordinary_precomp hΛ (![n, m]) (by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all)
    have hdom : N27_3K1.Dom V (0 : ℂ → ℝ) := ⟨hV, hVc, hVt, fun x _ =>
      (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) (s := univ)) x trivial⟩
    have h2 := ordLand hk (N28_2P9.gate_ahead hk) 𝒩 h𝒩 hN V 0 Λ _ _ _ _ hdom h1
    exact h2.mono fun y hy _ => hy
  have hstd : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  rw [← hlaw']
  have h3 : ∀ᵐ y ∂Λ, ∃ γ, Pool hk hG 𝒩 A (Prod.fst y : Fld V) γ := by
    filter_upwards [a1, a2] with y b1 b2
    have e1 : ∀ a j, rs j ∈ points V → z (Nat.pair a j) = rs j := fun a j h => by
      show (if _ then _ else _) = _
      rw [Nat.unpair_pair]; exact ite_eq_left h
    have e2 : ∀ a j, φ (Nat.pair a j) = A a := fun a j => by show A _ = _; rw [Nat.unpair_pair]
    refine ⟨fun a j => raysOf y (Nat.pair a j), fun a j h => ?_, fun a j a' j' h h' hne => ?_⟩
    · have := b1 (Nat.pair a j)
      rwa [e1 a j h, e2] at this
    · have := b2 (Nat.pair a j) (Nat.pair a' j') fun h => hne (Prod.ext (Nat.pair_eq_pair.1 h).1 (Nat.pair_eq_pair.1 h).2)
      rwa [e1 a j h, e1 a' j' h', e2, e2] at this
  exact ae_map_of_ae measurable_fst h3

/-- **On every sheet of the cone.** -/
def Pools {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (𝒩 : Set Nest) (A : ℕ → ℝ) (h : PlaneField) : Prop :=
  ∀ L : Lab, L.ok ⊤ → ∃ (V : Window) (f : Fld V) (γ : ℕ → ℕ → Ray), L.win ≤ V ∧ IsCompact (closure (points V)) ∧
    restrictField L.win f = L.sh.field L.win p h ∧ Pool hk hG 𝒩 A f γ

theorem ae_pools {p : Seed} (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {𝒩 : Set Nest}
    (h𝒩 : 𝒩.Countable) (hN : ∀ N ∈ 𝒩, N.valid) (A : ℕ → ℝ) : ∀ᵐ h ∂wpField p.r, Pools hk hG 𝒩 A h.rep := by
  refine of_plaw hp (?_ : ∀ᵐ h ∂plaw p, Pools hk hG 𝒩 A h)
  unfold Pools
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨ρ', hρ, hsub⟩ := hL.wider
  have hρ0 : 0 < ρ' := hL.1.trans hρ
  set W := ballWin (ratC L.q) ρ' with hWd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) hρ0
  have hin : insideCompactly L.win W := inside_disc hρ
  have hLW : L.win ≤ W := subset_closure.trans hin.2
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) ρ' := fun h0 =>
    (hsub (Metric.ball_subset_closedBall h0)).2 rfl
  have hcpt : IsCompact (closure (points W)) := by
    rw [hWd, points_ball]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hs1 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs2 : StandardBorelSpace (Fld L.win) := LQGMetric.standardBorelSpace_distOn L.win
  have hprob : IsProbabilityMeasure (gffLaw W 0) := N25_2.isProbabilityMeasure_gffLaw g1.2
    (continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet)
  let q : Fld L.win → Prop := fun H => ∃ (f : Fld W) (γ : ℕ → ℕ → Ray), restrictField L.win f = H ∧ Pool hk hG 𝒩 A f γ
  have a2 : ∀ᵐ T ∂gffLaw W 0, q (restrictField L.win T) :=
    (ae_pool_disc hk hG h𝒩 hN A g1 g2 g3 hcpt).mono fun T ⟨γ, hT⟩ => ⟨T, γ, rfl, hT⟩
  have a3 := ae_map_of_ae (N25_2.measurable_restrictField hLW) a2
  have hprob' := isProb_plaw hp
  have hid : HasLawOn (plaw p) (id : PlaneField → PlaneField) (Background.plane p.r).law := ⟨aemeasurable_id, Measure.map_id⟩
  have a4 := (field_ac hp (fits_conic hp) hid g1 (W := W) (fun _ _ => trivial) hL.ne hin.1 hin.2
    (l := L.sh) (discSheet_over hρ0 h0 L.N)).ae_le a3
  have hm : AEMeasurable (fun h : PlaneField => L.sh.field L.win p (id h)) (plaw p) :=
    ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hL.le)).aemeasurable
  exact (ae_of_ae_map hm a4).mono fun h ⟨f, γ, h1, h2⟩ _ => ⟨W, f, γ, hLW, hcpt, h1, h2⟩

end IGBlueprint.Lib.N40_3Fin
