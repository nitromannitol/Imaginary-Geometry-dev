import MoT.S15B51E

/-!
# Piece 15.B4, F: two neighbouring rays, and one more ray

* `pair_*`: the rays `j`, `j + 1` of a fan are a fan with the weights `pos w j`, `w (j+1)` and the rest; the sectors of this fan.
* `ext_law`: the chain with all rays is a function of the chain without the last ray and of independent noises, one for each bead; the last ray is read
  from the last ray but one and the noise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S15B51

open MoT.Anc MoT.Sk13
open MoT.S13F (pos pos_mem)

variable {γ : ℝ} {n : ℕ} {w : Fin (n + 1) → ℝ} {j j' : Fin n}

/-! ## Positions -/

theorem pos_ite (w : Fin (n + 1) → ℝ) (j : Fin n) : pos w j = ∑ k : Fin (n + 1), if k.1 ≤ j.1 then w k else 0 := by
  unfold pos
  rw [← Finset.sum_filter]
  congr 1
  ext k; simp [Fin.le_def]

theorem pos_first (h : j.1 = 0) : pos w j = w 0 := by
  rw [pos_ite, Fin.sum_univ_succ]
  simp [h]

theorem pos_next (h : j'.1 = j.1 + 1) : pos w j' = pos w j + w j'.castSucc := by
  have h0 : w j'.castSucc = ∑ k : Fin (n + 1), if k = j'.castSucc then w k else 0 := by simp
  rw [h0, pos_ite, pos_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (k = j'.castSucc) ↔ k.1 = j.1 + 1 := by rw [Fin.ext_iff, Fin.val_castSucc, h]
  simp only [e, h]
  split_ifs <;> first | omega | simp

theorem pos_last (h : j.1 + 1 = n) : ∑ i, w i = pos w j + w (Fin.last n) := by
  rw [pos_ite, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  congr 1
  rw [ite_eq_right (by simp), add_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [ite_eq_left (by have := k.2; simp; omega)]

/-- The weights of the rays `j`, `j'`. -/
def tri (w : Fin (n + 1) → ℝ) (j j' : Fin n) : Fin 3 → ℝ := ![pos w j, w j'.castSucc, ∑ i, w i - pos w j']

/-! ## Two neighbouring rays -/

theorem pair_sum (h : j'.1 = j.1 + 1) : pos w j + w j'.castSucc + (∑ i, w i - pos w j') = ∑ i, w i := by rw [pos_next h]; ring

theorem pair_rest (h : j'.1 = j.1 + 1) : w j'.castSucc + (∑ i, w i - pos w j') = ∑ i, w i - pos w j := by rw [pos_next h]; ring

theorem pair_law (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : j'.1 = j.1 + 1) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (decorate ρ (fanLaw γ w)).map (restr ![j, j']) = fan3 γ (pos w j) (w j'.castSucc) (∑ i, w i - pos w j') ρ := by
  refine fan_restr hγ hw _ ?_ (fun i => ?_) ρ
  · rw [S13S2.sum3]; exact pair_sum h
  · fin_cases i
    · exact S13S2.pos_zero
    · exact S13S2.pos_one.trans (pos_next h).symm

theorem pair_keep0 (r : RawChain (Dec hWin n)) : keep 0 (restr ![j, j'] r) = keep j r := by
  rw [keep_eq, keep_eq, restr_restr]; rfl

theorem pair_keep1 (r : RawChain (Dec hWin n)) : keep 1 (restr ![j, j'] r) = keep j' r := by
  rw [keep_eq, keep_eq, restr_restr]; rfl

theorem pair_left (r : RawChain (Dec hWin n)) : sector γ 0 (restr ![j, j'] r) = sector γ 0 (keep j r) := by
  rw [← S13S2.sector_keep0, pair_keep0]

theorem pair_right (r : RawChain (Dec hWin n)) : sector γ 2 (restr ![j, j'] r) = sector γ 1 (keep j' r) := by
  rw [← S13S2.sector_keep1, pair_keep1]

theorem pair_walls (h : j'.1 = j.1 + 1) (c : Fin n → Curve) : walls 1 (c ∘ ![j, j']) = walls j'.castSucc c := by
  refine walls_restr _ _ _ (by simp [h]) (fun _ _ => ?_) (by simp) (fun _ _ => ?_) c
  · show j = _
    exact Fin.ext (by simp [h])
  · show j' = _
    exact Fin.ext (by simp)

theorem pair_mid (h : j'.1 = j.1 + 1) (r : RawChain (Dec hWin n)) : sector γ 1 (restr ![j, j'] r) = sector γ j'.castSucc r :=
  sector_restr _ _ _ (pair_walls h) r

theorem first_walls (h : j.1 = 0) (c : Fin n → Curve) : walls 0 (c ∘ fun _ : Fin 1 => j) = walls 0 c := by
  refine walls_restr _ _ _ (by simp) (fun h => absurd h (by simp)) ⟨fun _ => ?_, fun _ => by simp⟩ (fun _ _ => Fin.ext (by simp [h])) c
  have := j.2; simp; omega

theorem last_walls (h : j.1 + 1 = n) (c : Fin n → Curve) : walls 1 (c ∘ fun _ : Fin 1 => j) = walls (Fin.last n) c := by
  refine walls_restr _ _ _ (by simp; omega) (fun _ _ => Fin.ext (by simp; omega)) (by simp) (fun h => absurd h (by simp)) c

theorem sector_first (h : j.1 = 0) (r : RawChain (Dec hWin n)) : sector γ 0 (keep j r) = sector γ 0 r := sector_restr _ _ _ (first_walls h) r

theorem sector_last (h : j.1 + 1 = n) (r : RawChain (Dec hWin n)) : sector γ 1 (keep j r) = sector γ (Fin.last n) r :=
  sector_restr _ _ _ (last_walls h) r

/-- One ray of a fan. -/
theorem keep_law (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (j : Fin n) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (decorate ρ (fanLaw γ w)).map (keep j) = cutAux γ (pos w j) (∑ i, w i - pos w j) ρ := by
  have hx := pos_mem hw j
  rw [cutAux_fan hγ hx.1 (sub_pos.2 hx.2)]
  refine fan_restr hγ hw _ (by simp) (fun i => ?_) ρ
  rw [pos_first (by omega)]; rfl

theorem measurable_keep (j : Fin n) : Measurable (keep j) := measurable_restr _

/-- **The two sides of each ray are independent wedges.** -/
theorem keep_sides (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (j : Fin n) {ρ : Measure (RawChain HField)} (h : Rep γ (∑ i, w i) ρ) :
    HasLawOn (decorate ρ (fanLaw γ w)) (fun r => sides γ (keep j r)) ((wedge γ (pos w j)).prod (wedge γ (∑ i, w i - pos w j))) := by
  have hx := pos_mem hw j
  have := h.prob
  refine law_map (measurable_keep j) ?_
  rw [keep_law hγ hw]
  exact sides_law hγ hx.1 (sub_pos.2 hx.2) (by rwa [add_sub_cancel])

/-! ## One more ray -/

/-- Add a last ray, which is read from the present last ray and the noise of the bead. -/
def ext {k : ℕ} (Ψ : Curve × I → Curve) (q : RawChain (Dec hWin (k + 1)) × (ℕ → I)) : RawChain (Dec hWin (k + 2)) :=
  attach (forget q.1, fun i => Fin.snoc (α := fun _ => Curve) (curveAt q.1 i) (Ψ (curveAt q.1 i (Fin.last k), q.2 i)))

theorem measurable_snoc {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {k : ℕ} {f : Ω → Fin k → X} {g : Ω → X} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun ω => Fin.snoc (α := fun _ => X) (f ω) (g ω) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hf

theorem measurable_ext {k : ℕ} {Ψ : Curve × I → Curve} (hΨ : Measurable Ψ) : Measurable (ext (k := k) Ψ) := by
  refine S15O1.measurable_attach.comp ((measurable_forget.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => ?_))
  have h : ∀ j, Measurable fun q : RawChain (Dec hWin (k + 1)) × (ℕ → I) => curveAt q.1 i j := fun j =>
    (S13S2.measurable_curveAt i j).comp measurable_fst
  exact measurable_snoc (measurable_pi_iff.2 h) (hΨ.comp ((h _).prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem ext_attach {k : ℕ} (Ψ : Curve × I → Curve) (x : RawChain HField) (c : ℕ → Fin (k + 1) → Curve) (ν : ℕ → I) :
    ext Ψ (attach (x, c), ν) = attach (x, fun i => Fin.snoc (α := fun _ => Curve) (c i) (Ψ (c i (Fin.last k), ν i))) := by
  unfold ext
  rw [forget_attach]
  funext i
  show (x i).map _ = (x i).map _
  rcases h : x i with _ | p
  · rfl
  · have : curveAt (attach (x, c)) i = c i := funext fun j => by simp [curveAt, attach, h]
    simp only [this]

theorem ext_some {k : ℕ} (Ψ : Curve × I → Curve) (r : RawChain (Dec hWin (k + 1))) (ν : ℕ → I) (i : ℕ) :
    ext Ψ (r, ν) i = (r i).map fun p => (p.1, p.2.1, Fin.snoc (α := fun _ => Curve) p.2.2 (Ψ (p.2.2 (Fin.last k), ν i))) := by
  show ((r i).map _).map _ = _
  rcases h : r i with _ | p
  · rfl
  · have : curveAt r i = p.2.2 := funext fun j => by simp [curveAt, h]
    simp [this]

theorem restr_ext {k : ℕ} (Ψ : Curve × I → Curve) (r : RawChain (Dec hWin (k + 1))) (ν : ℕ → I) : restr Fin.castSucc (ext Ψ (r, ν)) = r := by
  funext i
  show (ext Ψ (r, ν) i).map _ = _
  rw [ext_some, Option.map_map]
  refine (Option.map_congr (g := id) fun p _ => ?_).trans (Option.map_id_apply)
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  simp

theorem pair_ext {k : ℕ} (Ψ : Curve × I → Curve) (r : RawChain (Dec hWin (k + 1))) (ν : ℕ → I) :
    restr ![(Fin.last k).castSucc, Fin.last (k + 1)] (ext Ψ (r, ν)) = ext (k := 0) Ψ (keep (Fin.last k) r, ν) := by
  funext i
  show (ext Ψ (r, ν) i).map _ = _
  rw [ext_some, ext_some, Option.map_map]
  show _ = ((r i).map _).map _
  rw [Option.map_map]
  refine Option.map_congr fun p _ => ?_
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  fin_cases j
  · show Fin.snoc (α := fun _ => Curve) p.2.2 _ (Fin.last k).castSucc = Fin.snoc (α := fun _ => Curve) (fun _ : Fin 1 => p.2.2 (Fin.last k)) (Ψ (p.2.2 (Fin.last k), ν i)) (Fin.castSucc 0)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · show Fin.snoc (α := fun _ => Curve) p.2.2 _ (Fin.last (k + 1)) = Fin.snoc (α := fun _ => Curve) (fun _ : Fin 1 => p.2.2 (Fin.last k)) (Ψ (p.2.2 (Fin.last k), ν i)) (Fin.last 1)
    rw [Fin.snoc_last, Fin.snoc_last]

/-- **All rays from all but the last, and independent noises.** -/
theorem ext_law {k : ℕ} {μ : Measure (Fin (k + 2) → Curve)} {μ' : Measure (Fin (k + 1) → Curve)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Ψ : Curve × I → Curve} (hΨ : Measurable Ψ) (h : μ = (μ'.prod (volume : Measure I)).map fun q =>
      Fin.snoc (α := fun _ => Curve) q.1 (Ψ (q.1 (Fin.last k), q.2))) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    decorate ρ μ = ((decorate ρ μ').prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).map (ext Ψ) := by
  set ν := Measure.infinitePi fun _ : ℕ => (volume : Measure I) with hν
  let g : (Fin (k + 1) → Curve) × I → Fin (k + 2) → Curve := fun q => Fin.snoc (α := fun _ => Curve) q.1 (Ψ (q.1 (Fin.last k), q.2))
  have hg : Measurable g := measurable_snoc measurable_fst (hΨ.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd))
  let Z : (ℕ → (Fin (k + 1) → Curve) × I) → (ℕ → Fin (k + 1) → Curve) × (ℕ → I) := fun b => (fun i => (b i).1, fun i => (b i).2)
  have hZ : Measurable Z := by fun_prop
  have hG : Measurable fun (b : ℕ → (Fin (k + 1) → Curve) × I) i => g (b i) := measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
  have ha : Measurable fun p : (RawChain HField × (ℕ → Fin (k + 1) → Curve)) × (ℕ → I) => (attach p.1, p.2) :=
    (S15O1.measurable_attach.comp measurable_fst).prodMk measurable_snd
  have h1 : (Measure.infinitePi fun _ : ℕ => μ) = (Measure.infinitePi fun _ : ℕ => μ'.prod (volume : Measure I)).map fun b i => g (b i) := by
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => μ'.prod (volume : Measure I)) (fun _ => hg)]
    exact congrArg (fun m => Measure.infinitePi fun _ : ℕ => m) h
  have h2 : (decorate ρ μ').prod ν = ((ρ.prod (Measure.infinitePi fun _ : ℕ => μ')).prod ν).map (fun p => (attach p.1, p.2)) := by
    have := Measure.map_prod_map (ρ.prod (Measure.infinitePi fun _ : ℕ => μ')) ν S15O1.measurable_attach measurable_id
    rw [Measure.map_id] at this
    unfold decorate
    rw [asProb_eq, this]; rfl
  have h3 : (ρ.prod (Measure.infinitePi fun _ : ℕ => μ')).prod ν =
      (ρ.prod (Measure.infinitePi fun _ : ℕ => μ'.prod (volume : Measure I))).map (fun p => ((p.1, (Z p.2).1), (Z p.2).2)) := by
    have h4 : ρ.prod ((Measure.infinitePi fun _ : ℕ => μ').prod ν) =
        (ρ.prod (Measure.infinitePi fun _ : ℕ => μ'.prod (volume : Measure I))).map (Prod.map id Z) := by
      rw [← Measure.map_prod_map ρ _ measurable_id hZ, Measure.map_id]
      exact congrArg ρ.prod S13S2.unzip_law.symm
    rw [← (measurePreserving_prodAssoc ρ (Measure.infinitePi fun _ : ℕ => μ') ν).symm.map_eq, h4,
      Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hZ)]
    rfl
  have hz' : Measurable fun p : RawChain HField × (ℕ → (Fin (k + 1) → Curve) × I) => ((p.1, (Z p.2).1), (Z p.2).2) := by fun_prop
  have h5 := Measure.map_prod_map ρ (Measure.infinitePi fun _ : ℕ => μ'.prod (volume : Measure I)) measurable_id hG
  rw [Measure.map_id, ← h1] at h5
  rw [h2, h3, Measure.map_map ha hz', Measure.map_map (measurable_ext hΨ) (ha.comp hz')]
  unfold decorate
  rw [asProb_eq, h5, Measure.map_map S15O1.measurable_attach (measurable_id.prodMap hG)]
  congr 1
  funext p
  exact (ext_attach Ψ p.1 _ _).symm

end MoT.S15B51
