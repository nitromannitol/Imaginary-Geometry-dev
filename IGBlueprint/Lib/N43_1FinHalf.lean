import IGBlueprint.Lib.Stm28_3
import IGBlueprint.Lib.N43_1FinCopy
import IGBlueprint.Lib.N27_5FinOrd

/-!
# Node 43.1: an ordinary ray of a proper domain is a function of the field

`ray_known`: on the field of a proper domain there is a measurable map which samples the ray from a
given seed with a given angle. Two conditionally independent copies have the same stopped rays without
lift by the frozen 28.3 (`brc_exit`), and the same lift by the short helpers and the rule of first
contacts of the frozen 27.3 (`index_eq_zero_of_help`); so the ray is a function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N26_1Fin (bare)
open IGBlueprint.Lib.N25_1Fin (Rg ExitLaws exitLaws_of rg_proper)
open IGBlueprint.Lib.N28_2Fin (Fine IsPath RayStd decR encR measurable_decR measurable_encR decR_encR
  ae_fine measurable_moveField around_maps)
open IGBlueprint.Lib.N27_5Fin (Frozen27_3 ordinary_precomp Help help_of_confined)

/-- The frozen statement of node 28.3. -/
def Frozen28_3 : Prop := IGBlueprint.Lib.Stm.n28_3

theorem flow_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk

theorem chi_pos {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h := hk.1
  have h4 := hk.2
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 h
  have h2 : Real.sqrt k < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt h.le h4
  unfold chi QuantumZipper.chiC
  have h3 : 1 < 2 / Real.sqrt k := by rw [lt_div_iff₀ h1]; linarith
  linarith

theorem version_of (h283 : Frozen28_3) {k : ℝ} (hk : flowing k) :
    ∃ F, PlaneVersion (.flow k 0 0) F :=
  (h283 k 0 0 hk (by linarith [chi_pos hk])).2.2.2.1

theorem exists_dense (V : Window) (hV : (points V).Nonempty) : ∃ d : ℕ → ℂ, denseList V d := by
  have hne : Nonempty (points V) := hV.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (points V)
  refine ⟨fun n => (u n : ℂ), ?_, fun x hx => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (u n).2
  · have h1 : (⟨x, hx⟩ : points V) ∈ closure (range u) := hu ⟨x, hx⟩
    have h2 := image_closure_subset_closure_image continuous_subtype_val
      (mem_image_of_mem (Subtype.val : points V → ℂ) h1)
    rwa [← range_comp] at h2

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {V : Window} {m : ℂ → ℝ} {z : ℂ} {φ : ℝ}
  {h : Ω → Fld V} {γ : Ω → Ray}

/-- What a sample over a proper domain says. -/
theorem sample_proper (hVt : V ≠ ⊤) {p : Seed} (hs : RaySample (.proper V m) p P z φ h γ) :
    HasLawOn P (fun x => (γ x, moveField (around V z) z (φ * p.σ) (h x)))
      (maximal p (around V z) fun w => m (w + z) + φ * p.σ) := by
  have h1 := hs.2.2
  exact (ite_eq_right (show (Background.proper V m).U ≠ ⊤ from hVt) ▸ h1 : HasLawOn P _ _)

theorem exitLaws_around (hk : flowing k) (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V))
    (hm : Harmonic (points V) m) (hz : z ∈ points V) (c : ℝ) :
    ExitLaws (.flow k 0 0) (around V z) fun w => m (w + z) + c :=
  exitLaws_of N22_1Fin.n22_1_of (flow_good hk) (N30_2Around.properData_around c hV hVt hVc hm hz)

/-- The regular levels of a sample, and their codes as functions of the field. -/
theorem ae_levels (h283 : Frozen28_3) (hk : flowing k) (hV : Greenian V) (hVt : V ≠ ⊤)
    (hVc : IsConnected (points V)) (hm : Harmonic (points V) m)
    (hs : RaySample (.proper V m) (.flow k 0 0) P z φ h γ) :
    ∀ᵐ x ∂P, Rg (.flow k 0 0) (around V z) (γ x) ∧ ∀ n,
      brc (.flow k 0 0) (exhauster (around V z) n) (exhauster (around V z) (n + 1))
        (reduceField (Seed.flow k 0 0).r (restrictField (exhauster (around V z) (n + 1))
          (moveField (around V z) z (φ * (Seed.flow k 0 0).σ) (h x)))) =
      rayCode (bare (exhauster (around V z) n) (γ x n)) := by
  have hlaw := sample_proper hVt hs
  have hE := exitLaws_around (m := m) hk hV hVt hVc hm hs.1 (φ * (Seed.flow k 0 0).σ)
  have h1 : ∀ n, ∀ᵐ y ∂maximal (.flow k 0 0) (around V z) (fun w => m (w + z) + φ * (Seed.flow k 0 0).σ),
      brc (.flow k 0 0) (exhauster (around V z) n) (exhauster (around V z) (n + 1))
        (reduceField (Seed.flow k 0 0).r (restrictField (exhauster (around V z) (n + 1)) y.2)) =
      rayCode (bare (exhauster (around V z) n) (y.1 n)) := fun n => by
    have h2 := brc_exit (flow_good hk) (version_of h283 hk) hE.data (hE.ex.1 n).1 (hE.ex.1 (n + 1)).1
      (hE.ex.1 n).2
    rw [← (hE.max.2.2 n).2] at h2
    exact ae_of_ae_map (hE.max.2.2 n).1 h2
  have h3 := ae_all_iff.2 h1
  rw [← hlaw.2] at h3
  filter_upwards [rg_proper hE hlaw, ae_of_ae_map hlaw.1 h3] with x h4 h5
  exact ⟨h4, h5⟩

theorem ae_fine_proper {b : Background} (hk : flowing k) (hb : b.fits (.flow k 0 0))
    {h : Ω → Fld b.U} (hs : RaySample b (.flow k 0 0) P z φ h γ) :
    ∀ᵐ x ∂P, Fine (around b.U z) (γ x) :=
  ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (flow_good hk) (show (Seed.flow k 0 0).q < 4 from hk.2) hb hs

end Sample

/-- The seeds of the family: the seed twice, then every dense seed twice. -/
def twiceList (z : ℂ) (d : ℕ → ℂ) (n : ℕ) : ℂ := if n < 2 then z else d ((n - 2) / 2)

def pick (e : ℕ) (n : ℕ) : ℕ := if n = 0 then e else 2 * n + e

theorem pick_inj {e : ℕ} (_he : e < 2) : Function.Injective (pick e) := fun a b h => by
  unfold pick at h
  split_ifs at h <;> omega

theorem twice_pick {z : ℂ} {d : ℕ → ℂ} {e : ℕ} (_he : e < 2) (i : ℕ) :
    twiceList z d (pick e (i + 1)) = d i := by
  unfold twiceList pick
  rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (by omega)]
  congr 1; omega

section Copies

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {b : Background} {z : ℂ} {d : ℕ → ℂ}
  {φ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}

/-- **Both copies have short helpers in their own lists, and the rule holds between the lists.** -/
theorem ae_copies (h273 : Frozen27_3) (hd : denseList b.U d)
    (hF : OrdinaryFamily b k P (twiceList z d) (fun _ => φ) h γ) :
    ∀ᵐ x ∂P, (∀ i, Fine (around b.U (twiceList z d i)) (γ x i)) ∧
      (∀ e < 2, ∀ α β, Help (Passage.ray b.U z (γ x e) k φ)
        (fun i => Passage.ray b.U (twiceList z d (pick e (i + 1))) (γ x (pick e (i + 1))) k φ) k α β) ∧
      ∀ i j, i ≠ j → ∀ T s t,
        (Passage.ray b.U (twiceList z d i) (γ x i) k φ).firstAt
          (Passage.ray b.U (twiceList z d j) (γ x j) k φ) T s t →
        (Passage.ray b.U (twiceList z d i) (γ x i) k φ).rule
          (Passage.ray b.U (twiceList z d j) (γ x j) k φ) k s t := by
  have hk := hF.1
  have h1 : ∀ᵐ x ∂P, ∀ i, Fine (around b.U (twiceList z d i)) (γ x i) :=
    ae_all_iff.2 fun i => ae_fine_proper hk hF.2.1 (hF.2.2.2.2.1 i)
  have h2 : ∀ e < 2, ∀ᵐ x ∂P, ∀ r u v, r < u → u < v →
      (Passage.ray b.U z (γ x e) k φ).freshInterval r v →
      ∀ O ∈ 𝓝 ((Passage.ray b.U z (γ x e) k φ).pos r), ∃ i,
        (Passage.ray b.U z (γ x e) k φ).confinedHelper
          (Passage.ray b.U (twiceList z d (pick e (i + 1))) (γ x (pick e (i + 1))) k φ) k r u v O := by
    intro e he
    have h3 := ordinary_precomp hF (pick e) (pick_inj he)
    have h4 := (h273 k hk).1 b P (twiceList z d ∘ pick e) φ h (fun x i => γ x (pick e i)) h3 (by
      have : (fun i : ℕ => (twiceList z d ∘ pick e) (i + 1)) = d := funext fun i => twice_pick he i
      rw [this]; exact hd)
    have e0 : pick e 0 = e := rfl
    have e1 : twiceList z d e = z := by unfold twiceList; rw [ite_eq_left he]
    filter_upwards [h4] with x hx
    intro r u v hru huv hf O hO
    have hx' := hx r u v hru huv
    simp only [Function.comp, e0, e1] at hx'
    obtain ⟨i, hi, h5⟩ := hx' hf O hO
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact ⟨i, h5⟩
  have h3 : ∀ᵐ x ∂P, ∀ i j, i ≠ j → ∀ T s t,
        (Passage.ray b.U (twiceList z d i) (γ x i) k φ).firstAt
          (Passage.ray b.U (twiceList z d j) (γ x j) k φ) T s t →
        (Passage.ray b.U (twiceList z d i) (γ x i) k φ).rule
          (Passage.ray b.U (twiceList z d j) (γ x j) k φ) k s t := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun x h => absurd hij h
    have h4 := ordinary_precomp hF (![i, j]) (by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all)
    have h5 := (h273 k hk).2 b P _ _ h (fun x a => γ x (![i, j] a)) h4
    filter_upwards [h5] with x hx _
    exact hx.1
  filter_upwards [h1, h2 0 (by norm_num), h2 1 (by norm_num), h3] with x x1 x2 x3 x4
  refine ⟨x1, fun e he α β => ?_, x4⟩
  have e1 : twiceList z d e = z := by unfold twiceList; rw [ite_eq_left he]
  have pe : IsPath (Passage.ray b.U z (γ x e) k φ) := by
    have := (x1 e).isPath (p := .flow k 0 0) (θ := φ) (j := 0)
    rw [e1] at this; exact this
  refine help_of_confined pe (fun i => (x1 _).isPath) (fun i => rfl) fun r u v _ _ => ?_
  interval_cases e
  · exact x2 r u v
  · exact x3 r u v

end Copies

/-- **The ray of a proper domain is a function of the field.** -/
theorem ray_known (h273 : Frozen27_3) (h283 : Frozen28_3) {k : ℝ} (hk : flowing k) {V : Window}
    (hV : Greenian V) (hVt : V ≠ ⊤) (hVc : IsConnected (points V)) {m : ℂ → ℝ}
    (hm : Harmonic (points V) m) {z : ℂ} (hz : z ∈ points V) (φ : ℝ) :
    ∃ F : Fld V → Ray, Measurable F ∧
      RaySample (.proper V m) (.flow k 0 0) (gffLaw V m) z φ id F := by
  obtain ⟨d, hd⟩ := exists_dense V ⟨z, hz⟩
  have hz' : ∀ i, twiceList z d i ∈ points V := fun i => by
    unfold twiceList; split_ifs
    · exact hz
    · exact hd.1 ⟨_, rfl⟩
  obtain ⟨Λ, hF, hΛ⟩ := exists_familyM N22_1Fin.n22_1_of hk hV hVt hVc (twiceList z d) hz' φ hm
  have hprob : IsProbabilityMeasure Λ := hF.2.2.1
  have hs := hF.2.2.2.2.1
  have e0 : twiceList z d 0 = z := rfl
  have e1 : twiceList z d 1 = z := rfl
  -- the copies agree
  have heq : ∀ᵐ x ∂Λ, decR (x.2 0) = decR (x.2 1) := by
    have h0 := ae_levels h283 hk hV hVt hVc hm (hs 0)
    have h1 := ae_levels h283 hk hV hVt hVc hm (hs 1)
    rw [e0] at h0
    rw [e1] at h1
    filter_upwards [h0, h1, ae_copies h273 hd hF] with x ⟨r0, l0⟩ ⟨r1, l1⟩ ⟨x1, x2, x3⟩
    obtain ⟨j, hj⟩ := shift_of_bare r0 r1 fun n => by
      have h2 := (l0 n).symm.trans (l1 n)
      have g0 := good_bare (V := exhauster (around V z) n) (r0.adm n).good
      have g1 := good_bare (V := exhauster (around V z) n) (r1.adm n).good
      rw [← rayDecode_rayCode g0, ← rayDecode_rayCode g1, h2]
    have f0 : Fine (around V z) (decR (x.2 0)) := x1 0
    have f1 : Fine (around V z) (decR (x.2 1)) := x1 1
    have hj0 : j = 0 := by
      rw [hj] at f1
      refine index_eq_zero_of_help (θ := φ) (chi_pos hk).ne' f0 f1
        (c := fun i => Passage.ray V (twiceList z d (pick 0 (i + 1))) (decR (x.2 (pick 0 (i + 1)))) k φ)
        (c' := fun i => Passage.ray V (twiceList z d (pick 1 (i + 1))) (decR (x.2 (pick 1 (i + 1)))) k φ)
        (fun i => (x1 _).isPath) (fun i => (x1 _).isPath) (fun i j => x3 _ _ ?_)
        (x2 0 (by norm_num)) ?_
      · unfold pick; simp only [Nat.succ_ne_zero, ite_false]; omega
      · have := x2 1 (by norm_num)
        rw [hj] at this
        exact this
    rw [hj, hj0]
    funext n
    show _ = (decR (x.2 0) n).addIndex 0
    rw [N25_1Fin.addIndex_zero']
  -- so they are functions of the field
  have hgood : ∀ᵐ x ∂Λ, ∀ n, decR (x.2 0) n ∈ Good := by
    have h0 := ae_levels h283 hk hV hVt hVc hm (hs 0)
    filter_upwards [h0] with x hx n
    exact (hx.1.adm n).good
  obtain ⟨g, hg, hge⟩ := factor_of_copies (P := Λ) hF.2.2.2.2.2 (i := 0) (j := 1) (by norm_num) heq
    measurable_encR
  have hge' : ∀ᵐ x ∂Λ, decR (g x.1) = decR (x.2 0) := by
    filter_upwards [hge, hgood] with x h1 h2
    rw [← h1, decR_encR h2]
  have hFm : Measurable fun y => decR (g y) := measurable_decR.comp hg
  refine ⟨fun y => decR (g y), hFm, hz, hFm.aemeasurable, ?_⟩
  refine (ite_eq_right (show (Background.proper V m).U ≠ ⊤ from hVt)).mpr ?_
  have hmv : Measurable (moveField (around V z) z (φ * (Seed.flow k 0 0).σ) : Fld V → Fld (around V z)) :=
    measurable_moveField around_maps
  have hG : Measurable fun y : Fld V => (decR (g y), moveField (around V z) z (φ * (Seed.flow k 0 0).σ) y) :=
    hFm.prodMk hmv
  refine ⟨hG.aemeasurable, ?_⟩
  have hfst : Λ.map Prod.fst = gffLaw V m := by
    have h1 : Λ.map Prod.fst = (Background.proper V m).law := hF.2.2.2.1.2
    exact h1.trans (ite_eq_right hVt)
  show (gffLaw V m).map (fun y : Fld V =>
    (decR (g y), moveField (around V z) z (φ * (Seed.flow k 0 0).σ) y)) = _
  rw [← hfst, Measure.map_map hG measurable_fst]
  have h0 := hΛ 0
  rw [e0] at h0
  refine Eq.trans (Measure.map_congr ?_) h0
  filter_upwards [hge'] with x hx
  show (decR (g x.1), _) = _
  rw [hx]

end IGBlueprint.Lib.N43_1Fin
