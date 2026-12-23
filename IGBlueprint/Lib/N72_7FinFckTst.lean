import IGBlueprint.Lib.N72_7FinFckRd
import IGBlueprint.Lib.N72_7FinFckFst
import IGBlueprint.Lib.N42_1FinTest

/-!
# Node 72.7, the foot: `TestStep`

A stage is read up to the time `t` at its dyadic times (`pf`, `cp`); `Pz a t` says that these values are those of a continuous path. The time `t` is of the kind
`G` when this path is matched with an old strand, and of the kind `Φ` when the old test fires on the old strand before its last time. On the times of `G` the
condition `Φ` says that the clock has reached the old test (`clocked`). So the first time of both (`first_time`) is a test in the new clock: **`testStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Fck

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Fot.Tu IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N42_1Fin (Reg Cont StrandOK cutStage unread measurable_unread)
open IGBlueprint.RootData (stopped)
open InteractingSLE.Sec2.Assembly (dyad enc flr dyad_flr_le tendsto_dyad_flr measurable_flr)

/-! ### The path of a stage up to a time -/

/-- The path up to `t`, from the values at the dyadic times. -/
def pf (a : Stage) (t u : ℝ≥0) : ℂ := limUnder atTop fun n => a.η (dyad n (flr n (min u t)))

def cp (a : Stage) (t : ℝ≥0) : Pc × Pc := ec (pf a t)

/-- The values up to `t` are those of a continuous path. -/
def Pz (a : Stage) (t : ℝ≥0) : Prop := ∀ n k : ℕ, dyad n k ≤ t → pth (cp a t) (dyad n k) = a.η (dyad n k)

variable {a b : Stage} {s t : ℝ≥0}

theorem Pz.eq (h : Pz a t) (u : ℝ≥0) : pf a t u = pth (cp a t) (min u t) := by
  have h1 : (fun n => a.η (dyad n (flr n (min u t)))) = fun n => pth (cp a t) (dyad n (flr n (min u t))) :=
    funext fun n => (h _ _ ((dyad_flr_le n _).trans (min_le_right _ _))).symm
  unfold pf
  rw [h1]
  exact (((cont_pth (cp a t)).tendsto _).comp (tendsto_dyad_flr _)).limUnder_eq

theorem Pz.pth_cut (h : Pz a t) (hs : s ≤ t) : pth (cp a s) = fun u => pth (cp a t) (min u s) := by
  have h1 : pf a s = fun u => pth (cp a t) (min u s) := funext fun u => by
    have h2 : pf a s u = pf a t (min u s) := by
      unfold pf
      rw [min_eq_left ((min_le_right u s).trans hs)]
    rw [h2, h.eq, min_eq_left ((min_le_right u s).trans hs)]
  unfold cp at h1 ⊢
  rw [h1]
  exact pth_ec ((cont_pth _).comp (continuous_id.min continuous_const))

theorem Pz.cut (h : Pz a t) (hs : s ≤ t) : Pz a s := fun n k hd => by
  rw [h.pth_cut hs]
  show pth (cp a t) (min (dyad n k) s) = _
  rw [min_eq_left hd]
  exact h n k (hd.trans hs)

theorem pth_cont (h : Continuous a.η) (t : ℝ≥0) : pth (cp a t) = fun u => a.η (min u t) := by
  have h1 : pf a t = fun u => a.η (min u t) := funext fun u => ((h.tendsto _).comp (tendsto_dyad_flr _)).limUnder_eq
  unfold cp
  rw [h1]
  exact pth_ec (h.comp (continuous_id.min continuous_const))

theorem pz_cont (h : Continuous a.η) (t : ℝ≥0) : Pz a t := fun n k hd => by
  rw [pth_cont h]
  show a.η (min _ _) = _
  rw [min_eq_left hd]

theorem measurable_pf {α : Type*} [MeasurableSpace α] {a : α → Stage} (ha : Measurable a) {t : α → ℝ≥0} (ht : Measurable t) (u : ℝ≥0) :
    Measurable fun x => pf (a x) (t x) u := by
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun q : Stage × ℕ => q.1.η (dyad n q.2) := measurable_from_prod_countable_left fun k => PathMeasurable.measurable_eta_at (dyad n k)
  exact h.comp (ha.prodMk ((measurable_flr n).comp (measurable_const.min ht)))

theorem measurable_cp {α : Type*} [MeasurableSpace α] {a : α → Stage} (ha : Measurable a) {t : α → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => cp (a x) (t x) := measurable_ec fun _ _ => measurable_pf ha ht _

theorem measurableSet_pz : MeasurableSet {x : Stage × ℝ≥0 | Pz x.1 x.2} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.forall fun k =>
    Measurable.imp (measurableSet_setOfPred.1 (measurableSet_le measurable_const measurable_snd)) (measurableSet_setOfPred.1 ?_))
  exact measurableSet_eq_fun (measurable_pth (measurable_cp measurable_fst measurable_snd) measurable_const)
    ((PathMeasurable.measurable_eta_at _).comp measurable_fst)

/-! ### What is read up to a time -/

theorem read_eta (h : Stage.readAt a t = b.readAt t) {u : ℝ≥0} (hu : u ≤ t) : a.η u = b.η u := by
  have h1 := congrFun (congrArg (fun x => x.2.2.1) h) u
  have h2 : a.η (min t u) = b.η (min t u) := h1
  rwa [min_eq_right hu] at h2

theorem read_life (h : Stage.readAt a t = b.readAt t) (hs : s ≤ t) :
    (a.life ≤ (s : ℝ≥0∞) ↔ b.life ≤ (s : ℝ≥0∞)) ∧ ((s : ℝ≥0∞) ≤ a.life ↔ (s : ℝ≥0∞) ≤ b.life) := by
  have h1 : (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤ := congrArg (fun x => x.2.2.2) h
  have hs' : (s : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 hs
  split_ifs at h1 with c1 c2 c2
  · rw [h1]; exact ⟨Iff.rfl, Iff.rfl⟩
  · exact absurd (h1 ▸ c1) (by simp)
  · exact absurd (h1 ▸ c2) (by simp)
  · exact ⟨⟨fun h2 => absurd (h2.trans hs') c1, fun h2 => absurd (h2.trans hs') c2⟩,
      ⟨fun _ => hs'.trans (not_le.1 c2).le, fun _ => hs'.trans (not_le.1 c1).le⟩⟩

theorem cp_congr (h : ∀ u ≤ s, a.η u = b.η u) : cp a s = cp b s := by
  have h1 : pf a s = pf b s := funext fun u => by
    unfold pf
    exact congrArg (limUnder atTop) (funext fun n => h _ ((dyad_flr_le n _).trans (min_le_right _ _)))
  unfold cp
  rw [h1]

theorem pz_congr (h : ∀ u ≤ s, a.η u = b.η u) : Pz a s ↔ Pz b s := by
  unfold Pz
  rw [cp_congr h]
  exact forall_congr' fun n => forall_congr' fun k => imp_congr_right fun hd => by rw [h _ hd]

/-- The old strand, up to an earlier time of its clock, before the end of its life. -/
theorem read_fill (w : Word) {B : Stage} (hB : Continuous B.W) {x y : ℝ≥0} (hy : B.life = y) (hxy : x < y) (β : Bool) :
    Stage.readAt (unread (fill w (stopped B x), false)) x = Stage.readAt (unread (fill w B, β)) x := by
  have e : B.life.toNNReal = y := by rw [hy, ENNReal.toNNReal_coe]
  have h1 : (stopped B x).W ∘ min x = B.W ∘ min x := funext fun u => by
    show B.W (min x (min x u)) = B.W (min x u)
    rw [← min_assoc, min_self]
  have h2 : (stopped B x).η ∘ min x = B.η ∘ min x := funext fun u => by
    show B.η (min x (min x u)) = B.η (min x u)
    rw [← min_assoc, min_self]
  have h3 : (fun s i => (fun t => jc w (stopped B x).W s i (min t ((x : ℝ≥0∞)).toNNReal)) ∘ min x) =
      fun s i => (fun t => jc w B.W s i (min t B.life.toNNReal)) ∘ min x := funext fun s => funext fun i => funext fun u => by
    show jc w (stopped B x).W s i (min (min x u) ((x : ℝ≥0∞)).toNNReal) = jc w B.W s i (min (min x u) B.life.toNNReal)
    rw [e, ENNReal.toNNReal_coe, min_eq_left (min_le_left x u), min_eq_left ((min_le_left x u).trans hxy.le)]
    exact jc_congr w (hB.comp (continuous_const.min continuous_id)) hB s i fun v hv => congrArg B.W (min_eq_right (hv.trans (min_le_left _ _)))
  have h4 : (if (⊤ : ℝ≥0∞) ≤ x then (⊤ : ℝ≥0∞) else ⊤) = if (if β then B.life else ⊤) ≤ (x : ℝ≥0∞) then (if β then B.life else ⊤) else ⊤ := by
    have h5 : ¬ (if β then B.life else ⊤) ≤ (x : ℝ≥0∞) := by
      cases β
      · simp
      · simp only [ite_true, hy, not_le]; exact ENNReal.coe_lt_coe.2 hxy
    rw [ite_eq_right h5, ite_self]
  exact Prod.ext h1 (Prod.ext h3 (Prod.ext h2 h4))

/-! ### The test -/

/-- The first time of both conditions is a test in the new clock. -/
theorem testStep : TestStep := by
  intro k i _ hi L p w hL hp hw
  obtain ⟨S, F, hS, hF, hc, h⟩ := solver
  let dat : WordLog → Stage → ℝ≥0 → Dat := fun r a t => (p r, t, cp a t)
  let O : WordLog → Stage → ℝ≥0 → Stage := fun r a t => unread (fill (w r) (F (dat r a t)), decide (a.life ≤ (t : ℝ≥0∞)))
  let G : WordLog → Stage → ℝ≥0 → Prop := fun r a t => Pz a t ∧ (t : ℝ≥0∞) ≤ a.life ∧ dat r a t ∈ S
  let Φ : WordLog → Stage → ℝ≥0 → Prop := fun r a t => i.test (L r) (O r a t) ≤ (F (dat r a t)).life
  -- the clock
  have clocked : ∀ r a, Clocked (G r a) (Φ r a) := by
    rintro r a t ⟨h1, h2, h3⟩
    obtain ⟨B, σ, hB⟩ := (h (p r).1 (p r).2 t (cp a t)).1.1 h3
    have hFt : F (dat r a t) = B := (h (p r).1 (p r).2 t (cp a t)).2 _ _ hB
    refine ⟨i.test (L r) (O r a t), σ, hB.cont, hB.monot, fun s hs => ?_⟩
    have hBs : Mt (p r).1 (p r).2 s (pth (cp a s)) (stopped B (σ s)) fun t => σ (min t s) := (hB.cut hs).congr fun u hu => by
      rw [h1.pth_cut hs]; show pth _ (min u s) = _; rw [min_eq_left hu]
    have hFs : F (dat r a s) = stopped B (σ s) := (h (p r).1 (p r).2 s (cp a s)).2 _ _ hBs
    refine ⟨⟨h1.cut hs, (ENNReal.coe_le_coe.2 hs).trans h2, (h (p r).1 (p r).2 s (cp a s)).1.2 ⟨_, _, hBs⟩⟩, ?_⟩
    have hl : (F (dat r a s)).life = σ s := by rw [hFs]; rfl
    show i.test (L r) (O r a s) ≤ (F (dat r a s)).life ↔ _
    rw [hl]
    rcases hs.eq_or_lt with h4 | h4
    · rw [h4]
    · refine hi.2.2 (L r) _ _ (σ s) ?_
      have h5 : decide (a.life ≤ (s : ℝ≥0∞)) = false := decide_eq_false (not_le.2 ((ENNReal.coe_lt_coe.2 h4).trans_le h2))
      show Stage.readAt (unread (fill (w r) (F (dat r a s)), decide (a.life ≤ (s : ℝ≥0∞)))) _ = Stage.readAt (unread (fill (w r) (F (dat r a t)), _)) _
      rw [h5, hFs, hFt]
      exact read_fill (w r) hB.reg.fr.1 hB.life (hB.mono ⟨bot_le, hs⟩ ⟨bot_le, le_rfl⟩ h4) _
  -- measurability
  have ma : Measurable fun x : (WordLog × Stage) × ℝ≥0 => x.1.2 := measurable_fst.snd
  have mr : Measurable fun x : (WordLog × Stage) × ℝ≥0 => x.1.1 := measurable_fst.fst
  have md : Measurable fun x : (WordLog × Stage) × ℝ≥0 => dat x.1.1 x.1.2 x.2 := (hp.comp mr).prodMk (measurable_snd.prodMk (measurable_cp ma measurable_snd))
  have ml : Measurable fun x : (WordLog × Stage) × ℝ≥0 => x.1.2.life := PathMeasurable.measurable_life.comp ma
  have mt : Measurable fun x : (WordLog × Stage) × ℝ≥0 => (x.2 : ℝ≥0∞) := measurable_snd.coe_nnreal_ennreal
  have mG : MeasurableSet {x : (WordLog × Stage) × ℝ≥0 | G x.1.1 x.1.2 x.2} :=
    ((ma.prodMk measurable_snd) measurableSet_pz).inter ((measurableSet_le mt ml).inter (md hS))
  have mO : Measurable fun x : (WordLog × Stage) × ℝ≥0 => O x.1.1 x.1.2 x.2 :=
    measurable_unread.comp ((measurable_fill (hw.comp mr) (hF.comp md) fun _ => hc _).prodMk (N42_1Fin.measurable_decide (measurableSet_le ml mt)))
  have mΦ : MeasurableSet {x : (WordLog × Stage) × ℝ≥0 | Φ x.1.1 x.1.2 x.2} :=
    measurableSet_le (hi.1.comp ((hL.comp mr).prodMk mO)) (PathMeasurable.measurable_life.comp (hF.comp md))
  refine ⟨fun r a => frst (G r a) (Φ r a), measurable_frst (Ω := WordLog × Stage) (G := fun x => G x.1 x.2) (Φ := fun x => Φ x.1 x.2) mG mΦ, ?_, ?_⟩
  · -- only the readings up to `t` are used
    intro r a b t hab
    rw [frst_le (clocked r a), frst_le (clocked r b)]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    have h1 : ∀ u ≤ s, a.η u = b.η u := fun u hu => read_eta hab (hu.trans hs)
    have h2 := read_life hab hs
    have h3 : dat r a s = dat r b s := by show (p r, s, cp a s) = (p r, s, cp b s); rw [cp_congr h1]
    have h4 : O r a s = O r b s := by
      show unread (fill (w r) (F (dat r a s)), _) = unread (fill (w r) (F (dat r b s)), _)
      rw [h3, decide_eq_decide.2 h2.1]
    show (Pz a s ∧ _ ∧ dat r a s ∈ S) ∧ i.test (L r) (O r a s) ≤ (F (dat r a s)).life ↔ (Pz b s ∧ _ ∧ dat r b s ∈ S) ∧ i.test (L r) (O r b s) ≤ (F (dat r b s)).life
    rw [pz_congr h1, h2.2, h3, h4]
  · -- on matched strands it is the old test
    intro r a a' v' T T' he hκ ha ha' hT hT' hl hm
    obtain ⟨σ, h1, -⟩ := mt_of_mat he hκ ha.reg hT hm
    have h2 : Mt (p r).1 (p r).2 T' (pth (cp a' T')) (stopped (bare a) T) σ := h1.congr fun u hu => by
      rw [pth_cont ha'.reg.cont]; show a'.η (min u T') = _; rw [min_eq_left hu]
    have h3 : F (dat r a' T') = stopped (bare a) T := (h (p r).1 (p r).2 T' (cp a' T')).2 _ _ h2
    have h4 : G r a' T' := ⟨pz_cont ha'.reg.cont T', hT', (h (p r).1 (p r).2 T' (cp a' T')).1.2 ⟨_, _, h2⟩⟩
    have h5 : Φ r a' T' ↔ i.test (L r) a ≤ (T : ℝ≥0∞) := by
      show i.test (L r) (O r a' T') ≤ (F (dat r a' T')).life ↔ _
      have e1 : (F (dat r a' T')).life = T := by rw [h3]; rfl
      rw [e1]
      refine hi.2.2 (L r) _ _ T ?_
      have e2 : (a'.life ≤ (T' : ℝ≥0∞)) ↔ a.life ≤ (T : ℝ≥0∞) :=
        ⟨fun x => (hl.1 (le_antisymm hT' x)).ge, fun x => (hl.2 (le_antisymm hT x)).ge⟩
      show Stage.readAt (unread (fill (w r) (F (dat r a' T')), decide (a'.life ≤ (T' : ℝ≥0∞)))) T = _
      rw [h3, fill_cut ha.reg ha.pos hT, decide_eq_decide.2 e2, N42_1Fin.readAt_unread ha.reg.fr ha.reg.gen T, min_eq_left hT]
      rfl
    rw [frst_le (clocked r a'), ← h5]
    refine ⟨fun ⟨s, hs, _, h6⟩ => ?_, fun h6 => ⟨T', le_rfl, h4, h6⟩⟩
    obtain ⟨c, τ, -, hτ, h7⟩ := clocked r a' T' h4
    exact (h7 T' le_rfl).2.2 (((h7 s hs).2.1 h6).trans (ENNReal.coe_le_coe.2 (hτ hs)))

end IGBlueprint.Lib.N72_7Fin.Fot.Fck
