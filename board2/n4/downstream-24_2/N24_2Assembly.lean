import IGBlueprint.Lib.N24_2StepDecode
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N21_1PairStrongRecovery
import IGBlueprint.Lib.N21_1PairCodeRest
import IGBlueprint.Lib.N21_2DiskRechartRead
import IGBlueprint.Lib.N2_3Graph

/-! # Node 24.2 (Board-only draft): Path gluing, jointly Borel iteration, and full `n24_2` assembly

Complete end-to-end assembly of Node 24.2 from `DiskGraphPremise` (`n24_1.2`) and `RestartInvarianceProp`:
1. `glueRadial` / `measurable_glueRadial` / `glueRadial_eq`: measurable gluing of a sequence of
   recovered prefixes `(T_n, R_n)` via `RadialCode` (`decodeRadial`), agreeing identically with `r`
   whenever `r.life = ⊤`, `Continuous r.W ∧ ∀ i, Continuous (r.V i)`, `T_n → ∞`, and `R_n` agrees
   with `r` on `[0, T_n]`.
2. `pasteAngle` / `pasteRadialCode` + `measurable_pasteRadialCode` + `decodeRadial_pasteRadialCode_agree`:
   jointly measurable pasting of a prefix code on `[0, T]` with a restarted step code on `[0, ΔT]`.
3. `exists_jointly_measurable_universal_decoder`: lifts a per-word universal step decoder to
   **ONE jointly measurable** `U : CircleWord × DiskField → Z` via `N2_3Graph.exists_uniform_graph`
   on `diskK q b C`, then transfers to EVERY `J` with `DiskSurvival q b C a' J` using
   `J.map Prod.snd = gffLaw dWin (a'.harmonic q C) = (diskK q b C a').map Prod.snd`.
4. `iterDecode` (`Nat.rec` measurable iteration) + `n24_2_of_universal_graph` (4-line deduction of
   `Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

/-! ### Gluing a sequence of recovered prefixes via `RadialCode` -/

/-- Given a measurable sequence of horizon times `T : ℕ → DiskField → ℝ≥0`, select the first index `n`
with `t ≤ T n h` (or `0` if none exists). -/
def firstStepIdx (T : ℕ → DiskField → ℝ≥0) (t : ℝ≥0) (h : DiskField) : ℕ :=
  if hex : ∃ n, t ≤ T n h then Nat.find hex else 0

theorem measurable_firstStepIdx {T : ℕ → DiskField → ℝ≥0} (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) :
    Measurable (firstStepIdx T t) := by
  refine measurable_to_countable' fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have heq : firstStepIdx T t ⁻¹' {0} =
        {h | t ≤ T 0 h} ∪ (⋂ n : ℕ, {h | T n h < t}) := by
      ext h
      simp only [mem_preimage, mem_singleton_iff, firstStepIdx, mem_union, mem_setOf_eq, mem_iInter]
      by_cases hex : ∃ n, t ≤ T n h
      · rw [dif_pos hex]
        constructor
        · intro h0; left; have := Nat.find_spec hex; rwa [h0] at this
        · rintro (h0 | hall)
          · exact le_antisymm (Nat.find_le h0) (Nat.zero_le _)
          · obtain ⟨n, hn⟩ := hex; exact (not_lt_of_ge hn (hall n)).elim
      · rw [dif_neg hex]
        exact ⟨fun _ => Or.inr fun n => lt_of_not_ge fun hle => hex ⟨n, hle⟩, fun _ => rfl⟩
    rw [heq]
    exact (measurableSet_le measurable_const (hT 0)).union
      (MeasurableSet.iInter fun n => measurableSet_lt (hT n) measurable_const)
  · have heq : firstStepIdx T t ⁻¹' {k} =
        {h | t ≤ T k h} ∩ ⋂ j : Fin k, {h | T j.1 h < t} := by
      ext h
      simp only [mem_preimage, mem_singleton_iff, firstStepIdx, mem_inter_iff, mem_setOf_eq, mem_iInter]
      by_cases hex : ∃ n, t ≤ T n h
      · rw [dif_pos hex, Nat.find_eq_iff]
        constructor
        · rintro ⟨hk_le, hmin⟩; exact ⟨hk_le, fun j => lt_of_not_ge (hmin j.1 j.2)⟩
        · rintro ⟨hk_le, hmin⟩; exact ⟨hk_le, fun j hj => not_le_of_gt (hmin ⟨j, hj⟩)⟩
      · rw [dif_neg hex]
        exact ⟨fun h0 => (hk h0.symm).elim, fun h1 => (hex ⟨k, h1.1⟩).elim⟩
    rw [heq]
    exact (measurableSet_le measurable_const (hT k)).inter
      (MeasurableSet.iInter fun j => measurableSet_lt (hT j.1) measurable_const)

def glueW (T : ℕ → DiskField → ℝ≥0) (R : ℕ → DiskField → Radial) (h : DiskField) (t : ℝ≥0) : ℝ :=
  (R (firstStepIdx T t h) h).W t

def glueV (T : ℕ → DiskField → ℝ≥0) (R : ℕ → DiskField → Radial) (h : DiskField) (i : ℕ) (t : ℝ≥0) : ℝ :=
  (R (firstStepIdx T t h) h).V i t

def glueRadial (T : ℕ → DiskField → ℝ≥0) (R : ℕ → DiskField → Radial) (h : DiskField) : Radial :=
  decodeRadial (enc (glueW T R h), fun i => enc (glueV T R h i), ⊤)

theorem measurable_glueRadial {T : ℕ → DiskField → ℝ≥0} {R : ℕ → DiskField → Radial}
    (hT : ∀ n, Measurable (T n)) (hR : ∀ n, Measurable (R n)) :
    Measurable (glueRadial T R) := by
  have hW_eval (t : ℝ≥0) : Measurable (fun h : DiskField => glueW T R h t) := by
    have h1 : Measurable (fun p : ℕ × DiskField => (R p.1 p.2).W t) :=
      measurable_from_prod_countable_right fun n =>
        ((measurable_pi_apply t).comp N20_1T.measurable_W).comp (hR n)
    exact h1.comp ((measurable_firstStepIdx hT t).prodMk measurable_id)
  have hV_eval (i : ℕ) (t : ℝ≥0) : Measurable (fun h : DiskField => glueV T R h i t) := by
    have h1 : Measurable (fun p : ℕ × DiskField => (R p.1 p.2).V i t) :=
      measurable_from_prod_countable_right fun n =>
        ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp IGBlueprint.Lib.N20_1Z.measurable_V)).comp (hR n)
    exact h1.comp ((measurable_firstStepIdx hT t).prodMk measurable_id)
  have hW_enc : Measurable (fun h : DiskField => enc (glueW T R h)) :=
    IGBlueprint.Lib.OneStrong.measurable_enc.comp (measurable_pi_lambda _ hW_eval)
  have hV_enc : Measurable (fun h : DiskField => fun i => enc (glueV T R h i)) :=
    measurable_pi_lambda _ fun i =>
      IGBlueprint.Lib.OneStrong.measurable_enc.comp (measurable_pi_lambda _ (hV_eval i))
  exact measurable_decodeRadial.comp (hW_enc.prodMk (hV_enc.prodMk measurable_const))

theorem glueRadial_eq {T : ℕ → DiskField → ℝ≥0} {R : ℕ → DiskField → Radial}
    {h : DiskField} {r : Radial}
    (hcont : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hlife : r.life = ⊤)
    (htend : Tendsto (fun n => (T n h : ℝ)) atTop atTop)
    (hagree : ∀ n : ℕ, ∀ t ≤ T n h, (R n h).W t = r.W t ∧ ∀ i, (R n h).V i t = r.V i t) :
    glueRadial T R h = r := by
  have hex : ∀ t : ℝ≥0, ∃ n, t ≤ T n h := fun t => by
    obtain ⟨n, hn⟩ := (htend.eventually (eventually_ge_atTop (t : ℝ))).exists
    exact ⟨n, NNReal.coe_le_coe.1 hn⟩
  have hW_eq : glueW T R h = r.W := funext fun t => by
    unfold glueW firstStepIdx
    rw [dif_pos (hex t)]
    exact (hagree (Nat.find (hex t)) t (Nat.find_spec (hex t))).1
  have hV_eq (i : ℕ) : glueV T R h i = r.V i := funext fun t => by
    unfold glueV firstStepIdx
    rw [dif_pos (hex t)]
    exact (hagree (Nat.find (hex t)) t (Nat.find_spec (hex t))).2 i
  unfold glueRadial
  simp_rw [hW_eq, hV_eq]
  rw [← hlife]
  exact decodeRadial_encode hcont

/-! ### Jointly measurable pasting of consecutive `RadialCode` steps -/

/-- Paste angle code `c₁` on `[0, T]` with restarted angle code `c₂` on `[T, ∞)`. -/
def pasteAngle (T : ℝ≥0) (c₁ c₂ : PCode) : PCode :=
  enc (fun s : ℝ≥0 => if s ≤ T then decodeAngle c₁ s else decodeAngle c₂ (s - T))

theorem measurable_pasteAngle :
    Measurable (fun p : ℝ≥0 × PCode × PCode => pasteAngle p.1 p.2.1 p.2.2) := by
  refine IGBlueprint.Lib.OneStrong.measurable_enc.comp (measurable_pi_lambda _ fun s => ?_)
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (measurable_decodeAngle_eval.comp (measurable_snd.fst.prodMk measurable_const))
    (measurable_decodeAngle_eval.comp (measurable_snd.snd.prodMk
      (continuous_const.sub continuous_id |>.measurable.comp measurable_fst)))

/-- Paste `RadialCode` `c₁` on `[0, T]` with restarted `RadialCode` `c₂` on `[T, ∞)`. -/
def pasteRadialCode (T : ℝ≥0) (c₁ c₂ : RadialCode) : RadialCode :=
  (pasteAngle T c₁.1 c₂.1, fun i => pasteAngle T (c₁.2.1 i) (c₂.2.1 i), ⊤)

theorem measurable_pasteRadialCode :
    Measurable (fun p : ℝ≥0 × RadialCode × RadialCode => pasteRadialCode p.1 p.2.1 p.2.2) := by
  refine (measurable_pasteAngle.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd.fst).prodMk (measurable_fst.comp measurable_snd.snd)))).prodMk
    ((measurable_pi_lambda _ fun i => measurable_pasteAngle.comp (measurable_fst.prodMk
      (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd.fst))).prodMk
       ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd.snd)))))).prodMk
      measurable_const)

theorem decodeAngle_pasteAngle_agree {T Δ : ℝ≥0} {c₁ c₂ : PCode} {f : ℝ≥0 → ℝ}
    (hf : Continuous f)
    (h1 : ∀ s ≤ T, decodeAngle c₁ s = f s)
    (h2 : ∀ u ≤ Δ, decodeAngle c₂ u = f (T + u)) :
    ∀ s ≤ T + Δ, decodeAngle (pasteAngle T c₁ c₂) s = f s := by
  let g : ℝ≥0 → ℝ := fun s => if s ≤ T then decodeAngle c₁ s else decodeAngle c₂ (s - T)
  have hg_cont : Continuous g := by
    have hmatch : decodeAngle c₁ T = decodeAngle c₂ (T - T) := by
      rw [tsub_self, h1 T le_rfl, h2 0 bot_le, add_zero]
    -- Pasting two continuous functions at `T` where `decodeAngle c₁ T = decodeAngle c₂ 0` is continuous!
    refine continuous_iff_continuousAt.2 fun s => ?_
    rcases lt_trichotomy s T with hlt | rfl | hgt
    · exact ((continuous_decodeAngle c₁).continuousAt).congr
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu => by simp [g, le_of_lt hu])
    · have hleft : ContinuousWithinAt g (Iic T) T :=
        ((continuous_decodeAngle c₁).continuousWithinAt).congr
          (fun u hu => by simp [g, hu]) (by simp [g])
      have hright : ContinuousWithinAt g (Ici T) T := by
        have h2c : Continuous (fun u : ℝ≥0 => decodeAngle c₂ (u - T)) :=
          (continuous_decodeAngle c₂).comp (continuous_id.sub continuous_const)
        refine h2c.continuousWithinAt.congr (fun u hu => ?_) (by simp [g, hmatch])
        by_cases hle : u ≤ T
        · have huT : u = T := le_antisymm hle hu
          subst huT; simp [g, hmatch]
        · simp [g, hle]
      exact continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩
    · have h2c : Continuous (fun u : ℝ≥0 => decodeAngle c₂ (u - T)) :=
        (continuous_decodeAngle c₂).comp (continuous_id.sub continuous_const)
      exact h2c.continuousAt.congr
        (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun u hu => by simp [g, not_le_of_gt hu])
  intro s hs
  unfold pasteAngle
  rw [decodeAngle_enc hg_cont]
  dsimp only [g]
  split_ifs with hle
  · exact h1 s hle
  · have hlt : T < s := lt_of_not_ge hle
    have hsub : s - T ≤ Δ := tsub_le_iff_left.2 hs
    rw [h2 (s - T) hsub, add_tsub_cancel_of_le hlt.le]

theorem decodeRadial_pasteRadialCode_agree {T Δ : ℝ≥0} {c₁ c₂ : RadialCode} {r : Radial}
    (hcont : Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (h1 : ∀ s ≤ T, (decodeRadial c₁).W s = r.W s ∧ ∀ i, (decodeRadial c₁).V i s = r.V i s)
    (h2 : ∀ u ≤ Δ, (decodeRadial c₂).W u = (r.rest T).W u ∧ ∀ i, (decodeRadial c₂).V i u = (r.rest T).V i u) :
    ∀ s ≤ T + Δ,
      (decodeRadial (pasteRadialCode T c₁ c₂)).W s = r.W s ∧
      ∀ i, (decodeRadial (pasteRadialCode T c₁ c₂)).V i s = r.V i s := fun s hs =>
  ⟨decodeAngle_pasteAngle_agree hcont.1 (fun u hu => (h1 u hu).1) (fun u hu => (h2 u hu).1) s hs,
   fun i => decodeAngle_pasteAngle_agree (hcont.2 i) (fun u hu => (h1 u hu).2 i) (fun u hu => (h2 u hu).2 i) s hs⟩

/-! ### Jointly Borel upgrade of a per-word universal step decoder via `N2_3Graph.exists_uniform_graph` -/

/-- If for every legal `a'`, there is ONE Borel map `g_{a'} : DiskField → Z` (into a standard Borel
space `Z`) recovering a jointly measurable target `G (a', x)` almost surely under EVERY `J` with
`DiskSurvival q b C a' J`, then there is **ONE jointly measurable** `U : CircleWord × DiskField → Z`
recovering `G (a', x)` almost surely under EVERY legal `a'` and EVERY `J` with `DiskSurvival q b C a' J`. -/
theorem exists_jointly_measurable_universal_decoder {q b C : ℝ} (hq : 0 < q)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {G : CircleWord × DiskPair → Z} (hGm : Measurable G)
    (hPerWord : ∀ a' : CircleWord, a'.legal →
      ∃ g : DiskField → Z, Measurable g ∧
        ∀ J : Measure DiskPair, DiskSurvival q b C a' J → ∀ᵐ x ∂J, g x.2 = G (a', x)) :
    ∃ U : CircleWord × DiskField → Z, Measurable U ∧
      ∀ (a' : CircleWord), a'.legal → ∀ J : Measure DiskPair, DiskSurvival q b C a' J →
        ∀ᵐ x ∂J, U (a', x.2) = G (a', x) := by
  have hDK : DiskKernels q b C (diskK q b C) := Classical.epsilon_spec (n21_1 q b C hq).2
  have hPK : ProbKernelOn {a' : CircleWord | a'.legal} (diskK q b C) :=
    ⟨⟨hDK.1.1.choose, hDK.1.1.choose_spec.1, fun a' ha' => hDK.1.1.choose_spec.2 ha'.1⟩,
      fun a' ha' => hDK.1.2 a' ha'.1⟩
  obtain ⟨U, hUm, hU⟩ := N2_3Graph.exists_uniform_graph
    (F := fun (_ : CircleWord) (x : DiskPair) => x.2)
    (G := fun a' x => G (a', x)) hPK (measurable_snd.comp measurable_snd) hGm
  refine ⟨U, hUm, fun a' ha' J hJ => ?_⟩
  obtain ⟨g, hgm, hg⟩ := hPerWord a' ha'
  have hK : DiskSurvival q b C a' (diskK q b C a') := diskSurvival_of_diskKernels hq hDK ha'
  have hrecK : Recovers (diskK q b C a') Prod.snd (fun x => G (a', x)) :=
    ⟨measurable_snd.aemeasurable, g, hgm, hg (diskK q b C a') hK⟩
  have hUK : ∀ᵐ x ∂diskK q b C a', U (a', x.2) = g x.2 := by
    filter_upwards [hU a' ha' hrecK, hg (diskK q b C a') hK] with x h1 h2
    exact h1.trans h2.symm
  have hEqM : MeasurableSet {h : DiskField | U (a', h) = g h} :=
    measurableSet_eq_fun (hUm.comp measurable_prodMk_left) hgm
  have hUG_gff : ∀ᵐ h ∂gffLaw dWin (a'.harmonic q C), U (a', h) = g h := by
    rw [← hK.2.1.2]
    exact (ae_map_iff measurable_snd.aemeasurable hEqM).2 hUK
  have hUG_J : ∀ᵐ x ∂J, U (a', x.2) = g x.2 := by
    rw [← hJ.2.1.2] at hUG_gff
    exact (ae_map_iff measurable_snd.aemeasurable hEqM).1 hUG_gff
  filter_upwards [hUG_J, hg J hJ] with x h1 h2
  exact h1.trans h2

/-! ### Core 4-line deduction of Node 24.2 from a universal Borel graph `F : DiskField → Radial` -/

/-- If ONE measurable `F : DiskField → Radial` recovers `x.1` from `x.2` almost surely under EVERY
`DiskSurvival q b C a J`, then for every such `J`:
1. `Recovers J Prod.snd Prod.fst`, and
2. `J = diskK q b C a`. -/
theorem n24_2_of_universal_graph {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal)
    {F : DiskField → Radial} (hFm : Measurable F)
    (hUniv : ∀ J : Measure DiskPair, DiskSurvival q b C a J → ∀ᵐ x ∂J, F x.2 = x.1)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  have hK : DiskSurvival q b C a (diskK q b C a) :=
    diskSurvival_of_diskKernels hq (Classical.epsilon_spec (n21_1 q b C hq).2) ha
  have hFJ : ∀ᵐ x ∂J, F x.2 = x.1 := hUniv J hJ
  have hFK : ∀ᵐ x ∂diskK q b C a, F x.2 = x.1 := hUniv (diskK q b C a) hK
  refine ⟨⟨measurable_snd.aemeasurable, F, hFm, hFJ⟩, ?_⟩
  have hgraph_eq (M : Measure DiskPair) (hM : DiskSurvival q b C a M)
      (hFM : ∀ᵐ x ∂M, F x.2 = x.1) :
      M = (gffLaw dWin (a.harmonic q C)).map (fun h => (F h, h)) := by
    have h1 : (fun x : DiskPair => (F x.2, x.2)) =ᵐ[M] id :=
      hFM.mono fun x hx => Prod.ext hx rfl
    calc M = M.map id := Measure.map_id.symm
      _ = M.map (fun x : DiskPair => (F x.2, x.2)) := (Measure.map_congr h1).symm
      _ = (M.map Prod.snd).map (fun h => (F h, h)) := by
        rw [Measure.map_map (hFm.prodMk measurable_id) measurable_snd]; rfl
      _ = (gffLaw dWin (a.harmonic q C)).map (fun h => (F h, h)) := by rw [hM.2.1.2]
  rw [hgraph_eq J hJ hFJ, hgraph_eq (diskK q b C a) hK hFK]

end IGBlueprint.Lib.N24_2
