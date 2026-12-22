import IGBlueprint.Lib.N27_5FinConG
import IGBlueprint.Lib.N27_5FinHRBack
import IGBlueprint.Lib.N27_5Rpm
import IGBlueprint.Lib.N27_5KerMoveAll

/-!
# Node 27.5, the conic side: the arcs of a stopped ray

`law_hits`: for a ray and its field stopped at the exit from a window, the arcs between two fixed times after a new
tip, in a disc and off the past, are represented given the field. This is the step in one fibre over the past at the
tip, and the passage from the fibres to the joint law, for which the event has to be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (Adm Good hits measurableSet_good_hits onGood measurable_onGood onGood_eq
  measurable_exitTime)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N27_1Fin (phiL aC Logs phys kcap inest)
open IGBlueprint.Lib.N27_3K7 (rcd)
open IGBlueprint.Lib.N27_5FinHR (joint_ae own_stop' ae_new_all')
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

variable {l : Sheet} {U V N : Window} {m : ℤ} {p : Seed} {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window} {c : ℂ}
  {ρ : ℝ}

/-- The field on the sheet depends on the field in the disc only. -/
theorem sheetF_restrict (hl : l.over (ballWin c ρ)) {W : Window} (hWU : W ≤ U)
    (hcW : ∀ y ∈ ball c ρ, y - l.z ∈ points W) (h : Fld U) :
    sheetF p l m (ballWin c ρ) (restrictField W h) = sheetF p l m (ballWin c ρ) h := by
  have hpb : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq
  have hW : ∀ y ∈ points (ballWin c ρ), y - l.z ∈ points W := fun y hy => hcW y (hpb ▸ hy)
  have hc := N28_2Fin.continuousOn_insertion hl p
  rw [sheetF_eq hl hW, sheetF_eq hl fun y hy => hWU (hW y hy), ← N27_3Fin.pullAdd_self hWU,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z) (a := fun _ => 0) (g := fun w => w + -l.z)
      (b := fun w => l.insertion p w + m * p.r) differentiableOn_id (injOn_id _) (fun _ hz => hWU hz) continuousOn_const
      (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
      (fun y hy => by have := hW y hy; rwa [sub_eq_add_neg] at this) (hc.add continuousOn_const)]
  exact N4_6FieldRead.pullAdd_congr_on _ (fun _ _ => rfl) fun _ _ => zero_add _

theorem measurable_sheetF (hcU : ∀ y ∈ ball c ρ, y - l.z ∈ points U) :
    Measurable (sheetF p l m (ballWin c ρ) : Fld U → Fld (ballWin c ρ)) := by
  have hpb : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq
  have h1 : Measurable (moveField (ballWin c ρ) (-l.z) 0 : Fld U → Fld (ballWin c ρ)) :=
    N28_2Fin.measurable_moveField fun y hy => by
      have := hcU y (hpb ▸ hy); rwa [sub_eq_add_neg] at this
  have h2 : Measurable fun f : Fld (ballWin c ρ) => l.field (ballWin c ρ) p f :=
    (N25_2.measurable_add_fld _).comp (N2_3R.measurable_restrictField le_rfl)
  exact (N25_2.measurable_add_fld _).comp (h2.comp h1)

/-- **The event is measurable.** -/
theorem exists_hitM [Countable ι] {k : ℝ} (hk : flowing k) (hw : Basis (points N) w) (q : ℕ → ℂ)
    (hcU : ∀ y ∈ ball c ρ, y - l.z ∈ points U) (s : ℝ) {r v : ℝ} (hrv : r < v) {O' D : Set ℂ} (hO' : IsOpen O')
    (hD : IsOpen D) (hDc : D ⊆ ball c ρ) :
    ∃ S : Set (ExitPair U), MeasurableSet S ∧ ∀ x : ExitPair U, Adm p V x.1 → (x ∈ S ↔
      (v ≤ x.1.exitTime V → (∀ y ∈ Ioc s v, x.1.η y ∈ ball (c - l.z) ρ ∧ x.1.η y ∉ x.1.trace s) →
        x.1.η r + l.z ∈ O' → (∀ y ∈ Icc r v, x.1.η y + l.z ∈ D) →
        HitsK (.flow k 0 0) 0 q w (sheetF p l m (ballWin c ρ) x.2) O' D (arc (fun y => x.1.η y + l.z) r v))) := by
  have hpb : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq
  obtain ⟨M, hM, hMe⟩ := exists_stayM (c - l.z) ρ s v
  obtain ⟨f, hf, hfe⟩ := exists_arcM l.z hrv.le
  have hct : Continuous fun y : ℂ => y + l.z := continuous_id.add continuous_const
  set C₁ : Set ℂ := (fun y => y + l.z) ⁻¹' O'ᶜ with hC₁
  set C₂ : Set ℂ := (fun y => y + l.z) ⁻¹' Dᶜ with hC₂
  have c₁ : IsClosed C₁ := hO'.isClosed_compl.preimage hct
  have c₂ : IsClosed C₂ := hD.isClosed_compl.preimage hct
  have hH := measurableSet_hitsK repMeas (p := .flow k 0 0) (good_flow hk) hw.pair q 0 (U := ballWin c ρ) hO'
    (hDc.trans hpb.ge)
  let A : Set PlaneRay := {e | v ≤ onGood (fun e => e.exitTime V) e} ∩ M ∩ (Good ∩ hits C₁ r r)ᶜ ∩ (Good ∩ hits C₂ r v)ᶜ
  have hA : MeasurableSet A := (((measurableSet_le measurable_const (measurable_onGood (measurable_exitTime V))).inter
    hM).inter (measurableSet_good_hits c₁ _ _).compl).inter (measurableSet_good_hits c₂ _ _).compl
  refine ⟨(Prod.fst ⁻¹' A)ᶜ ∪ (fun x : ExitPair U => (sheetF p l m (ballWin c ρ) x.2, f x.1)) ⁻¹' _,
    (measurable_fst hA).compl.union ((((measurable_sheetF hcU).comp measurable_snd).prodMk
      (hf.comp measurable_fst)) hH), fun x hx => ?_⟩
  have hg : x.1 ∈ Good := hx.good
  have e1 : x.1 ∈ A ↔ v ≤ x.1.exitTime V ∧ (∀ y ∈ Ioc s v, x.1.η y ∈ ball (c - l.z) ρ ∧ x.1.η y ∉ x.1.trace s) ∧
      x.1.η r + l.z ∈ O' ∧ ∀ y ∈ Icc r v, x.1.η y + l.z ∈ D := by
    show ((v ≤ onGood (fun e => e.exitTime V) x.1 ∧ x.1 ∈ M) ∧ ¬ (x.1 ∈ Good ∧ x.1 ∈ hits C₁ r r)) ∧
      ¬ (x.1 ∈ Good ∧ x.1 ∈ hits C₂ r v) ↔ _
    rw [onGood_eq hg, hMe _ hg hx.tendsto, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ⟨fun h => ?_, fun h h1 => ?_⟩
      ⟨fun h y hy => ?_, fun h h1 => ?_⟩
    · by_contra h1; exact h ⟨hg, r, ⟨le_rfl, le_rfl⟩, h1⟩
    · obtain ⟨-, t, ht, h2⟩ := h1
      obtain rfl : t = r := le_antisymm ht.2 ht.1
      exact h2 h
    · by_contra h1; exact h ⟨hg, y, hy, h1⟩
    · obtain ⟨-, t, ht, h2⟩ := h1
      exact h2 (h t ht)
  have e2 : x ∈ (Prod.fst ⁻¹' A)ᶜ ∪ (fun x : ExitPair U => (sheetF p l m (ballWin c ρ) x.2, f x.1)) ⁻¹'
      {y | HitsK (.flow k 0 0) 0 q w y.1 O' D y.2} ↔ (x.1 ∈ A →
        HitsK (.flow k 0 0) 0 q w (sheetF p l m (ballWin c ρ) x.2) O' D (f x.1)) :=
    imp_iff_not_or.symm
  rw [e2, e1, hfe _ hg]
  exact ⟨fun h a b c d => h ⟨a, b, c, d⟩, fun h ⟨a, b, c, d⟩ => h a b c d⟩

/-- **The arcs of a stopped ray after a new tip.** -/
theorem law_hits [Countable ι] (hp : p.good) (hk : flowing p.q) (hS : ShortHelpers p.q) {m₀ : ℂ → ℝ}
    (hU : properData U m₀) (hV : exitWindow V U) (hq : denseList N q) (hw : Basis (points N) w) (m : ℤ) (s : ℝ)
    (hcN : ball c ρ ⊆ points N) (hcl : closure (ball (c - l.z) ρ) ⊆ points V) (h0 : (0 : ℂ) ∉ ball (c - l.z) ρ)
    (hl : l.over (ballWin c ρ)) {r v : ℝ} (hsr : s < r) (hrv : r < v) {O' D : Set ℂ} (hO' : IsOpen O')
    (hD : IsOpen D) (hDc : D ⊆ ball c ρ) :
    ∀ᵐ x ∂exitJoint p m₀ V U, s ≤ x.1.exitTime V → (∀ u < s, x.1.η u ≠ x.1.η s) → x.1.η s ∈ ball (c - l.z) ρ →
      l.log (x.1.η s + l.z) = deck m (x.1.tipLog s) → v ≤ x.1.exitTime V →
      (∀ y ∈ Ioc s v, x.1.η y ∈ ball (c - l.z) ρ ∧ x.1.η y ∉ x.1.trace s) → x.1.η r + l.z ∈ O' →
      (∀ y ∈ Icc r v, x.1.η y + l.z ∈ D) →
        HitsK (.flow p.q 0 0) 0 q w (sheetF p l m (ballWin c ρ) x.2) O' D (arc (fun y => x.1.η y + l.z) r v) := by
  have hVU : V ≤ U := fun z hz => hV.2.2.2 (subset_closure hz)
  have hpb : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq
  have hsh : ∀ y, y ∈ ball c ρ ↔ y - l.z ∈ ball (c - l.z) ρ := fun y => by
    rw [mem_ball_iff_norm, mem_ball_iff_norm, sub_sub_sub_cancel_right]
  have hcU : ∀ y ∈ ball c ρ, y - l.z ∈ points U := fun y hy => hVU (hcl (subset_closure ((hsh y).1 hy)))
  have hJ₀ := (N29_6Fin.exit_ac hp hU hV (N22_1Fin.uniqueExit _ hp _ _ hU V hV)).1
  have hpr₀ : IsProbabilityMeasure (exitJoint p m₀ V U) := hJ₀.1.1
  have hstop : exitStop V (exitJoint p m₀ V U) (capT V s) := N24_3Fin.stop_min (N22_1Fin.ae_adm hJ₀) s
  obtain ⟨hprob, hstd, hadm, hm, K, hK, hKx⟩ := own_stop' hp hU hV hstop
  set J := exitJoint p m₀ V U
  obtain ⟨S, hSm, hSe⟩ := exists_hitM (V := V) (p := p) (l := l) (m := m) hk hw q hcU s hrv hO' hD hDc
  have hpr : ∀ᵐ x ∂J, IsProbabilityMeasure (K (rcdAt (capT V s) x.1)) := hKx.mono fun x h => h.1
  have hrec : ∀ᵐ x ∂J, ∀ᵐ x' ∂K (rcdAt (capT V s) x.1), rcdAt (capT V s) x'.1 = rcdAt (capT V s) x.1 :=
    hKx.mono fun x h => h.2.1.mono fun _ h => h.1
  have j := joint_ae hstd hm hSm aemeasurable_id hK hpr hrec
  filter_upwards [hadm, hKx, ae_new_all' hp hk.2 hU hV, j] with x h1 ⟨h2, h3, h4⟩ h5 b hs hfr hmem hlog
  refine (hSe x h1.1).1 (b ?_)
  have hT : capT V s x.1 = s := min_eq_left hs
  have hrcd : rcdAt (capT V s) x.1 = rcd x.1 s := by unfold rcdAt; rw [hT]; rfl
  rw [hrcd] at h2 h3 h4 ⊢
  have hg : x.1.geometricTo (x.1.exitTime V) := h1.1.2.1.1
  have hN : New x.1 s := h5 s hs hfr
  obtain ⟨o, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, q₀, X, hB, hε⟩ := exists_tipN (V := V) hN hg hs hp hmem h0 hcl
  have X0 : TipX x.1 s p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ 1 1 := X 1 one_pos
  have hmap : ∀ u ∈ H, chartMap x.1 s o G u + l.z ∈ points (ballWin c ρ) := fun u hu => by
    rw [hpb, hsh, add_sub_cancel_right]; exact (cell_subset _ _ _ _ (hB.mapsTo hu)).1
  have hturn := log_turn X0.C X0.L (by rw [X0.w]; rfl) hg hs hl hmap
    (by rw [hpb, hsh, add_sub_cancel_right]; exact hmem) hlog
  have hrec' : ∀ᵐ x' ∂K (rcd x.1 s), x'.1.absolute s = x.1.absolute s ∧ Adm p V x'.1 := by
    filter_upwards [h3] with x' hx'
    have a1 : capT V s x'.1 = s := congrArg Prod.fst hx'.1
    have a2 : x'.1.absolute (capT V s x'.1) = x.1.absolute s := congrArg Prod.snd hx'.1
    rw [a1] at a2; exact ⟨a2, hx'.2.1⟩
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hfib : ∀ n : ℕ, ∀ᵐ x' ∂K (rcd x.1 s), ∃ y, ChordQ p.q q w (fun u => chartMap x.1 s o G u + l.z)
      (fun v => aC (x.1.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn) (n + 1) y ∧
      Matched x.1 s p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ (n + 1) 1 x' y := fun n => by
    have Xn := X (n + 1) (hn n)
    have hA := X0.C.aC_lift X0.L
    have hmH : ∀ u ∈ points (mid ((n : ℝ) + 1) 1), u ∈ H := fun u hu => mid_up hu
    have hc := chord_hits hk hS (clMove hk) Xn l.z (A := fun v => aC (x.1.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn)
      ((hA.1.mono hmH).add continuousOn_const) (fun u hu => by
        obtain ⟨a1, a2⟩ := hA.2 u (hmH u hu)
        refine ⟨a1, a2.trans ?_⟩
        congr 1
        unfold cis fullTurn
        push_cast
        rw [show ((aC (x.1.trace s) ℓ₁ ℓ₂ ℓ₃ u : ℂ) + m * (2 * π)) * Complex.I =
          aC (x.1.trace s) ℓ₁ ℓ₂ ℓ₃ u * Complex.I + m * (2 * π * Complex.I) by ring, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]) hq hw
      (fun u hu => hcN (hpb ▸ hmap u (hmH u hu)))
    have ht := h4 o (inest G k₀ (n + 1) 1) (by rw [Xn.w]; exact (lifted_absolute _ _ _).symm) Xn.usable Xn.unf (by
      intro z hz
      show localCoord ((x.1.absolute s).inv s) (o.f z) ∈ _
      rw [inv_absolute, inv_eq hg hs]
      exact Xn.maps hz)
    exact Xn.to_ray hVU hp hg hs hrec' ht (Q := ChordQ p.q q w (fun u => chartMap x.1 s o G u + l.z)
      (fun v => aC (x.1.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn) (n + 1)) hc
  filter_upwards [hrec', ae_all_iff.2 hfib] with x' a1 a2
  exact (hSe x' a1.2).2 fun b1 b2 b3 b4 => hits_of_matched hp (fun n => X (n + 1) (hn n)) hB hε hl hcU hturn a1.1 a1.2 a2
    hsr hrv b1 b2 hO' hD b3 b4

end IGBlueprint.Lib.N27_5Fin
