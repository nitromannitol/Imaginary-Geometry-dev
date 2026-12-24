import IGBlueprint.Lib.N11_4ShaWal
import IGBlueprint.Lib.N11_4ShhDed
import IGBlueprint.Lib.N65_1FinGluR
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N8_2ArcTwist

/-! # Node 11.4, the middle of a walk, `BackStep`: the strokes are read from the path

`after_nc`, `drop`: a common first part of two paths can be dropped (no path is asked to be simple). `wal_same`: two environments with the same records have
the same flank off the windows of the ends. `ded_same`: and the same dead points of the flank. `cut_same`: from the same path the first stroke of a given path is the same in both. `front`: of two walks along
one path the shorter one is a beginning of the longer one. `count_same`, `last_same`: the number of strokes and the last stroke. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Env Ref see Rule wal rdg wnd core ded)
open IGBlueprint.Lib.N11_4Sdg (sd)
open IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)

local notation "I" => unitInterval

/-! ### Curves -/

/-- The rest of a join which is not constant. -/
theorem after_nc {P Y : Curve} (h : P.finish = Y.start) (hn : (P.join Y).trace.Nontrivial) : (P.join Y).after P = Y := by
  obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split h
  have h3 : 0 < N1_1.Lc (P.join Y) := by
    rcases (N1_1.Lc_nonneg (P.join Y)).lt_or_eq with h4 | h4
    · exact h4
    · obtain ⟨_, ⟨s, -, rfl⟩, _, ⟨r, -, rfl⟩, hxy⟩ := hn
      exact absurd (N10_9Fin.run_const h4.symm s r) hxy
  have h4 := N1_1.after_part (P.join Y) ha h3
  rwa [e1, e2] at h4

theorem start_ne {σ : Curve} (h : σ.Simple) : σ.finish ≠ σ.start := fun e =>
  one_ne_zero (h ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ e)

theorem simple_nt {σ : Curve} (h : σ.Simple) : σ.trace.Nontrivial :=
  ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, (start_ne h).symm⟩

theorem join_start {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := by
  obtain ⟨t, ht, e⟩ := N10_9Fin.prefix_join h
  have h1 : ((a.join b).part 0 t).start = (a.join b).start := N31_6.start_part (a.join b) 0 t
  rw [e] at h1
  exact h1.symm

/-- **A common first part can be dropped.** -/
theorem drop {m σ R : Curve} (h : m.finish = σ.start) (hs : σ.Simple) (hp : (m.join σ).Prefix R) : σ.Prefix (R.after m) := by
  obtain ⟨e1, e2⟩ := N64_2Fin.join_after hp
  set ζ := R.after (m.join σ)
  have h2 : σ.finish = ζ.start := (N1_1.join_finish _ _ h).symm.trans e2
  have e3 : R = m.join (σ.join ζ) := by rw [← N8_2Arc.join_assoc h h2, e1]
  have h3 : m.finish = (σ.join ζ).start := by rw [N11_4Shh.join_start h2]; exact h
  have h4 : (m.join (σ.join ζ)).trace.Nontrivial := by
    refine (simple_nt hs).mono ?_
    rw [N42_1JoinGeometry.trace_join h3, N42_1JoinGeometry.trace_join h2]
    exact subset_union_left.trans subset_union_right
  rw [e3, after_nc h3 h4]
  exact N10_9Fin.prefix_join h2

/-- A path is not longer than a beginning of it. -/
theorem no_back {m σ : Curve} (h : m.finish = σ.start) (hs : σ.Simple) (hp : (m.join σ).Prefix m) : False := by
  have ht : (m.join σ).trace.Nontrivial := by
    refine (simple_nt hs).mono ?_
    rw [N42_1JoinGeometry.trace_join h]; exact subset_union_right
  have h3 : 0 < N1_1.Lc (m.join σ) := by
    rcases (N1_1.Lc_nonneg (m.join σ)).lt_or_eq with h4 | h4
    · exact h4
    · obtain ⟨_, ⟨s, -, rfl⟩, _, ⟨r, -, rfl⟩, hxy⟩ := ht
      exact absurd (N10_9Fin.run_const h4.symm s r) hxy
  obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split h
  obtain ⟨t, h0, e⟩ := hp
  have l1 := congrArg N1_1.Lc e
  have l2 := congrArg N1_1.Lc e1
  rw [N1_1.Lc_part _ h0] at l1
  rw [N1_1.Lc_part _ ha] at l2
  have l3 : a = 1 := by
    have := h0.2; have := ha.2; have := N1_1.Lc_nonneg m
    nlinarith
  rw [l3] at e2
  have h5 : ∀ s, σ.run s = (m.join σ).run 1 := fun s => by
    have h6 := congrArg (fun c : Curve => c.run s) (e2.symm.trans (N7_4.part_self_eq_const (m.join σ) 1))
    exact h6.trans (N7_3Base.curve_const_run _ _)
  exact start_ne hs ((h5 1).trans (h5 0).symm)

variable {A : Scheme} {Φ : Strand A}

/-! ### The flank -/

/-- **The records tell the flank off the windows.** -/
theorem wal_same (H : Geo Φ) {G : Set (Curve × Curve)} {v v' : View} (hv : v ∈ goodV Φ G) (hv' : v' ∈ goodV Φ G) (e : v.1 = v'.1) {q : Sph}
    (hq : q ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) (h : q ∈ wal Φ (resY Φ.i v)) : q ∈ wal Φ (resY Φ.i v') := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · unfold resY at h ⊢
    rw [hi, ite_eq_left rfl] at h ⊢
    exact h
  obtain ⟨-, b, -, -, s⟩ := hv
  obtain ⟨-, b', -, -, s'⟩ := hv'
  generalize resY Φ.i v = y at *
  generalize resY Φ.i v' = y' at *
  have ew : ∀ y, wal Φ y = y.trace := fun y => by unfold wal flk; rw [ite_eq_left rfl, hi, ite_eq_right Bool.false_ne_true]
  rw [ew] at h ⊢
  have fy := b hi
  have fy' := b' hi
  have es : (Φ.seen y).1 = (Φ.seen y').1 := by rw [s, s']; exact congrArg Prod.snd e
  have yr := N11_3Fin.run_cont y
  have yr' := N11_3Fin.run_cont y'
  obtain ⟨r, -, -, R, -⟩ := all_times H.first first_before (first_test fy)
  obtain ⟨r', -, -, R', -⟩ := all_times H.first first_before (first_test fy')
  have q1 := read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) H.first ((firstTest_iff y).1 fy).1 R
  have q1' := read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) H.first ((firstTest_iff y').1 fy').1 R'
  have es' : N14_1.centralRecordRead (fst₁ Φ).V (chord true y) = N14_1.centralRecordRead (fst₁ Φ).V (chord true y') := by
    unfold Strand.seen at es
    rw [hi] at es
    exact es
  have e0 : seg y.run (r .bottom) (1 - r .top) = seg y'.run (r' .bottom) (1 - r' .top) := q1.1.symm.trans (es'.trans q1'.1)
  have K : Cut2 _ (wnd Φ .bottom) _ (wnd Φ .top) y.run (r .bottom) (1 - r .top) := R .bottom
  have K' : Cut2 _ (wnd Φ .bottom) _ (wnd Φ .top) y'.run (r' .bottom) (1 - r' .top) := R' .bottom
  have hq0 : ∀ e, q ∉ wnd Φ e := by
    have ea : Φ.a = .top := by unfold Strand.a endA; rw [hi]; rfl
    have eb : Φ.b = .bottom := by unfold Strand.b endB; rw [hi]; rfl
    rw [ea, eb] at hq
    rintro (_ | _)
    · exact fun h => hq (Or.inr h)
    · exact fun h => hq (Or.inl h)
  obtain ⟨u, hu, rfl⟩ := h
  have h1 : r .bottom ≤ u := by
    by_contra h2; exact hq0 _ (K.near_a u ⟨hu.1, (not_le.1 h2).le⟩)
  have h2 : u ≤ 1 - r .top := by
    by_contra h2; exact hq0 _ (K.near_b u ⟨(not_le.1 h2).le, hu.2⟩)
  have h3 : y.run u ∈ (seg y.run (r .bottom) (1 - r .top)).trace := (N11_4Rdn.seg_mem yr K.memσ K.memβ K.lt.le).2 ⟨u, ⟨h1, h2⟩, rfl⟩
  rw [e0] at h3
  obtain ⟨u', hu', e1⟩ := (N11_4Rdn.seg_mem yr' K'.memσ K'.memβ K'.lt.le).1 h3
  exact ⟨u', ⟨K'.memσ.1.trans hu'.1, hu'.2.trans K'.memβ.2⟩, e1⟩

/-- **The records tell the dead points of the flank.** -/
theorem ded_same {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) {G : Set (Curve × Curve)} {v v' : View} (hv : v ∈ goodV Φ G) (hv' : v' ∈ goodV Φ G) (e : v.1 = v'.1)
    {q : Sph} (h : q ∈ ded Φ (resY Φ.i v)) : q ∈ ded Φ (resY Φ.i v') := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · have hd : ∀ y, q ∈ ded Φ y ↔ rdg Φ q ≤ -2 := fun y => by show (if Φ.i then _ else _) ↔ _; rw [ite_eq_left hi]
    exact (hd _).2 ((hd _).1 h)
  have hd : ∀ y, q ∈ ded Φ y ↔ (q ∈ closure Φ.s.physicalRay → ∀ᶠ r : ℝ in 𝓝[<] ‖value q‖, pnt Φ r ∈ wal Φ y → rdg Φ (pnt Φ r) ≤ -2) := fun y => by
    show (if Φ.i then _ else _) ↔ _
    rw [ite_eq_right (by rw [hi]; exact Bool.false_ne_true)]; rfl
  refine (hd _).2 fun hq => ?_
  have h0 : ∀ᶠ r : ℝ in 𝓝[<] ‖value q‖, r ≠ 0 := by
    rcases (norm_nonneg (value q)).lt_or_eq with h0 | h0
    · filter_upwards [Ioo_mem_nhdsLT h0] with r hr using hr.1.ne'
    · rw [← h0]; filter_upwards [self_mem_nhdsWithin] with r hr using (mem_Iio.1 hr).ne
  filter_upwards [(hd _).1 h hq, h0] with r h1 h0 hw
  rcases lt_or_gt_of_ne h0 with hr | hr
  · exact (rdg_neg hi hr).le
  by_cases hn : pnt Φ r ∈ wnd Φ Φ.a ∪ wnd Φ Φ.b
  · obtain ⟨e', hn⟩ : ∃ e', pnt Φ r ∈ wnd Φ e' := hn.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    rcases le_or_gt (e'.wallValue Φ.u) 0 with hs | hs
    · exact h1 (((N11_4Sha.ray_wal hv.2.1 fun _ => hs).symm.subset ⟨pnt_ray hr, hn⟩).1)
    · have h2 := N11_4Sha.prof_val T.hp T.geo T.ok (pnt_ray hr) hn (fun h => hr.ne' (by
        have := congrArg (fun q => ‖value q‖) h
        rw [show ‖value (pnt Φ r)‖ = r from pnt_norm hr.le] at this
        rw [this]; show ‖(0 : ℂ)‖ = 0; exact norm_zero)) (OnePoint.coe_ne_infty _)
      rw [pnt_norm hr.le] at h2
      rw [rdg_pos hi hr, h2, max_eq_left (by linarith)]; norm_num
  · exact h1 (wal_same T.geo hv' hv e.symm hn hw)

/-! ### One stroke -/

variable {x y x' y' m σ σ' R : Curve} {u u' : Curve × Curve}

theorem cut_prefix (h : Cut Φ x y u m σ) (h' : Cut Φ x' y' u' m σ') (hw : ∀ q, q ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → q ∈ wal Φ y → q ∈ wal Φ y')
    (hd : ∀ q, q ∈ ded Φ y → q ∈ ded Φ y') (hp : σ.Prefix σ') : σ = σ' := by
  obtain ⟨r, hr, e⟩ := hp
  have hf : σ.finish = σ'.run r := by rw [← e]; exact N1_1J.part_finish σ' 0 r
  have hm : σ.finish ∈ σ'.trace ∩ (Φ.V Φ.b ∪ (wal Φ y' ∩ (ded Φ y' \ {σ'.start}))) := by
    refine ⟨by rw [hf]; exact ⟨r, hr, rfl⟩, ?_⟩
    rcases h.stop with h1 | h1
    · exact Or.inl h1.2.1
    · exact Or.inr ⟨hw _ h1.2.2.1 h1.1, hd _ h1.2.1, by rw [h'.start, ← h.start]; exact start_ne h.simple⟩
  have h1 : σ'.run r = σ'.run 1 := hf.symm.trans (h'.first hm)
  have h2 := h'.simple hr ⟨zero_le_one, le_rfl⟩ h1
  rw [← e, h2, N1_1.part_zero_one]

/-- **The first stroke of a path is the same in two environments with the same records.** -/
theorem cut_same (h : Cut Φ x y u m σ) (h' : Cut Φ x' y' u' m σ') (hw : ∀ q, q ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → (q ∈ wal Φ y ↔ q ∈ wal Φ y'))
    (hd : ∀ q, q ∈ ded Φ y ↔ q ∈ ded Φ y') (hp : (m.join σ).Prefix R) (hp' : (m.join σ').Prefix R) : σ = σ' := by
  obtain ⟨t, ht, e⟩ := drop h.start.symm h.simple hp
  obtain ⟨t', ht', e'⟩ := drop h'.start.symm h'.simple hp'
  rcases le_total t t' with hl | hl
  · exact cut_prefix h h' (fun q hq => (hw q hq).1) (fun q => (hd q).1) (by rw [← e, ← e']; exact N63_6Fin.part_part' _ ht' ht hl)
  · exact (cut_prefix h' h (fun q hq => (hw q hq).2) (fun q => (hd q).2) (by rw [← e, ← e']; exact N63_6Fin.part_part' _ ht ht' hl)).symm

/-! ### The walks along one path -/

variable {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph} {r : Rule Ref} {F : Set (Ref × Curve)}

/-- The path after a stroke begins with the stroke. -/
theorem next_prefix (X : Fam Φ n B G w φ f) (K : RuleOK Φ G w φ r F) {y : Env} (hy : y ∈ envS Φ G w φ)
    (hc : Cut Φ (resX y.1) (resY Φ.i y.1) y.2 m σ) : (m.join σ).Prefix (r.nx ((see y, m), σ)) := by
  by_cases hV : σ.finish ∈ Φ.V Φ.b
  · rw [K.gate y hy m σ hV]; exact N10_6.prefix_refl _
  · obtain ⟨-, h7, -⟩ | ⟨h7, -, h8, -⟩ := hc.stop
    · exact absurd h7 hV
    obtain ⟨r₀, r₁, h0, e0, hst, e⟩ := K.foot y hy m σ h7 h8
    have lf := leg_facts (sd Φ) (lane_of hy.1.1.1 (X.bed _ hy.1).1.bed).chart.2 r₀ r₁
    rw [e]
    exact N10_9Fin.prefix_join ((N1_1.join_finish _ _ hc.start.symm).trans (e0.symm.trans lf.1.symm))

/-- What is known of a stroke of the walk. -/
def Stp (Φ : Strand A) (y : Env) (m σ : Curve) : Prop :=
  m.finish ∉ Φ.V Φ.b ∧ Keep Φ (resY Φ.i y.1) y.2 m ∧ Cut Φ (resX y.1) (resY Φ.i y.1) y.2 m σ

/-- A walk of `k` strokes from the path `m` to the path `m'`, read from the front. -/
inductive Wlk (Φ : Strand A) (r : Rule Ref) (y : Env) : ℕ → Curve → Curve → Prop
  | nil (m : Curve) : Wlk Φ r y 0 m m
  | cons (k : ℕ) (m σ m' : Curve) : Stp Φ y m σ → Wlk Φ r y k (r.nx ((see y, m), σ)) m' → Wlk Φ r y (k + 1) m m'

theorem Wlk.snoc {y : Env} {k : ℕ} {a b σ : Curve} (h : Wlk Φ r y k a b) (hs : Stp Φ y b σ) : Wlk Φ r y (k + 1) a (r.nx ((see y, b), σ)) := by
  induction h with
  | nil m => exact .cons 0 m σ _ hs (.nil _)
  | cons k m σ' m' h1 _ ih => exact .cons (k + 1) m σ' _ h1 (ih hs)

theorem walk_of {y : Env} {j : ℕ} {m : Curve} (h : Hist Φ r y j m) : Wlk Φ r y j (r.ini (see y)) m := by
  induction h with
  | zero => exact .nil _
  | succ j m σ _ h1 h2 h3 ih => exact ih.snoc ⟨h1, h2, h3⟩

theorem Wlk.pre (X : Fam Φ n B G w φ f) (K : RuleOK Φ G w φ r F) {y : Env} (hy : y ∈ envS Φ G w φ) {k : ℕ} {a b : Curve} (h : Wlk Φ r y k a b) :
    a.Prefix b := by
  induction h with
  | nil m => exact N10_6.prefix_refl _
  | cons k m σ m' h1 _ ih =>
    exact StrongMarkov.prefix_trans (N10_9Fin.prefix_join h1.2.2.start.symm) (StrongMarkov.prefix_trans (next_prefix X K hy h1.2.2) ih)

/-- **Of two walks along one path the shorter one is a beginning of the longer one.** -/
theorem front (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (K : RuleOK Φ G w φ r F) {y y' : Env} (hy : y ∈ envS Φ G w φ) (hy' : y' ∈ envS Φ G w φ)
    (e : see y = see y') {R : Curve} {k : ℕ} {m a : Curve} (h : Wlk Φ r y k m a) (hp : a.Prefix R) :
    ∀ {k' : ℕ} {a' : Curve}, Wlk Φ r y' k' m a' → k ≤ k' → a'.Prefix R → ∃ l, k' = k + l ∧ Wlk Φ r y' l a a' := by
  induction h with
  | nil m => exact fun {k' a'} h' _ _ => ⟨k', (Nat.zero_add _).symm, h'⟩
  | cons k m σ a h1 h2 ih =>
    intro k' a' h' hk hp'
    cases h' with
    | nil => exact absurd hk (Nat.not_succ_le_zero _)
    | cons k' _ σ' _ h1' h2' =>
      have q := StrongMarkov.prefix_trans (StrongMarkov.prefix_trans (next_prefix X K hy h1.2.2) (h2.pre X K hy)) hp
      have q' := StrongMarkov.prefix_trans (StrongMarkov.prefix_trans (next_prefix X K hy' h1'.2.2) (h2'.pre X K hy')) hp'
      have ev : y.1.1 = y'.1.1 := congrArg (fun q : Ref => q.1) e
      have es : σ = σ' := cut_same h1.2.2 h1'.2.2 (fun q hq => ⟨wal_same T.geo hy.1 hy'.1 ev hq, wal_same T.geo hy'.1 hy.1 ev.symm hq⟩)
        (fun q => ⟨ded_same T hy.1 hy'.1 ev, ded_same T hy'.1 hy.1 ev.symm⟩) q q'
      rw [← es, ← e] at h2'
      obtain ⟨l, hl, W⟩ := ih hp h2' (Nat.le_of_succ_le_succ hk) hp'
      exact ⟨l, by omega, W⟩

/-- **The number of strokes.** -/
theorem count_same (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (K : RuleOK Φ G w φ r F) {y y' : Env} (hy : y ∈ envS Φ G w φ) (hy' : y' ∈ envS Φ G w φ)
    (e : see y = see y') {j j' : ℕ} {m : Curve} (h : Hist Φ r y j m) (h' : Hist Φ r y' j' m) : j = j' := by
  have key : ∀ {y y' : Env} {j j' : ℕ}, y ∈ envS Φ G w φ → y' ∈ envS Φ G w φ → see y = see y' → Hist Φ r y j m → Hist Φ r y' j' m → j ≤ j' → j = j' := by
    intro y y' j j' hy hy' e h h' hj
    have W := walk_of h'
    rw [← e] at W
    obtain ⟨l, hl, W⟩ := front T X K hy hy' e (walk_of h) (N10_6.prefix_refl _) W hj (N10_6.prefix_refl _)
    cases W with
    | nil => exact hl.symm
    | cons l _ σ _ h1 h2 =>
      exact (no_back h1.2.2.start.symm h1.2.2.simple (StrongMarkov.prefix_trans (next_prefix X K hy' h1.2.2) (h2.pre X K hy'))).elim
  rcases le_total j j' with hj | hj
  · exact key hy hy' e h h' hj
  · exact (key hy' hy e.symm h' h hj).symm

/-- **The last stroke.** -/
theorem last_same (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (K : RuleOK Φ G w φ r F) {y y' : Env} (hy : y ∈ envS Φ G w φ) (hy' : y' ∈ envS Φ G w φ)
    (e : see y = see y') {j j' : ℕ} {m σ m' σ' : Curve} (h : Hist Φ r y j m) (hs : Stp Φ y m σ) (h' : Hist Φ r y' j' m') (hs' : Stp Φ y' m' σ')
    (eR : r.nx ((see y, m), σ) = r.nx ((see y', m'), σ')) : m = m' ∧ σ = σ' := by
  have hj := count_same T X K hy hy' e (Hist.succ j m σ h hs.1 hs.2.1 hs.2.2) (eR ▸ Hist.succ j' m' σ' h' hs'.1 hs'.2.1 hs'.2.2)
  have p1 := next_prefix X K hy hs.2.2
  have p1' := next_prefix X K hy' hs'.2.2
  rw [← eR] at p1'
  have W := walk_of h'
  rw [← e] at W
  obtain ⟨l, hl, W⟩ := front T X K hy hy' e (walk_of h) (StrongMarkov.prefix_trans (N10_9Fin.prefix_join hs.2.2.start.symm) p1) W (by omega)
    (StrongMarkov.prefix_trans (N10_9Fin.prefix_join hs'.2.2.start.symm) p1')
  obtain rfl : l = 0 := by omega
  cases W
  have ev : y.1.1 = y'.1.1 := congrArg (fun q : Ref => q.1) e
  exact ⟨rfl, cut_same hs.2.2 hs'.2.2 (fun q hq => ⟨wal_same T.geo hy.1 hy'.1 ev hq, wal_same T.geo hy'.1 hy.1 ev.symm hq⟩)
        (fun q => ⟨ded_same T hy.1 hy'.1 ev, ded_same T hy'.1 hy.1 ev.symm⟩) p1 p1'⟩

end IGBlueprint.Lib.N11_4Shh
