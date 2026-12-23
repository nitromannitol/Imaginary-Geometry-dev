import IGBlueprint.Lib.N48_2FinEnv
import IGBlueprint.Lib.N36_2FinMkt
import IGBlueprint.Lib.N36_2FinFieDet
import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 48.2: the piece up to the label and the order of the marks

`Sc.marks`: the times of the marks on the piece are dense and have the opposite order. `piece_eq`: two scenes with one disk and one label whose marks
after `m` have the same order have the same piece. `order_eq`: conversely the piece, with the order of the marks off the disk, determines the order of the
marks after `m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N36_2Fin (Lnk fw um usr_lt_iff link at_time mark_times later)

local notation "I" => unitInterval

/-- The marks of the disk after `m`. -/
def Jm (q : ℕ → ℂ) (c : Contour) (i m : ℕ) (l : Lens) : Set ℕ := {a | q a ∈ points (l.window (q i)) ∧ c.through (q m) < c.through (q a)}

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L₁ R₁ : ℕ → Ray} {c c₁ : Contour} {i m : ℕ} {l : Lens} {B B₁ : Curve} {ℓ : ℂ}

namespace Sc
variable (S : Sc k q u L R c i m l B ℓ)
include S

/-- The coordinate of a mark. -/
theorem at_lb {a : ℕ} (ha : q a ∈ points (l.window (q i))) : N36_2Fin.At l (q i) (q a) (-(lb l (q i) (q a))⁻¹) := by
  obtain ⟨h1, h2⟩ := lb_spec S.ext ha
  rw [exch_pt (N43_5Fin.ne_zero_of_H h1)] at h2
  exact ⟨inv_H h1, h2⟩

theorem lb_m : lb l (q i) (q m) = ℓ := by
  obtain ⟨g, K⟩ := link S.geo S.walls
  have h1 := (lb_spec S.ext S.mark).2.trans S.atq.symm
  have h2 : ∀ {x : ℂ}, x ∈ H → exchange (pt x) ∈ half := fun {x} hx => by
    rw [exch_pt (N43_5Fin.ne_zero_of_H hx)]; exact ⟨_, inv_H hx, rfl⟩
  exact OnePoint.coe_injective (exch_inj (K.bij.injOn (h2 (lb_spec S.ext S.mark).1) (h2 S.lab) h1))

/-- **The clock of the piece.** -/
theorem clk : ∃ (g : I → I) (φ : I → ℝ) (sm : I),
    Lnk (l.traversalOf (q i) (c.side (q i) .right)) (l.chartAt (q i)) (fw c (q i)) (N36_2Fin.vis l (q i)) g ∧ Continuous φ ∧
      StrictAnti φ ∧ (g sm : ℝ) = um c (q i) (q m) ∧ sm < 1 ∧
      (∀ x, sm ≤ x → φ x ∈ I ∧ (B.byLabel ℓ).run (φ x) = exchange ((l.traversalOf (q i) (c.side (q i) .right)).run x)) ∧
      ∀ r ∈ I, ∃ x, sm ≤ x ∧ φ x = r := by
  obtain ⟨g, K⟩ := link S.geo S.walls
  obtain ⟨e, he⟩ := S.rev.clock
  set A₀ := l.traversalOf (q i) (c.side (q i) .right) with hA₀
  obtain ⟨⟨T0, T1⟩, T2⟩ := S.rev.time S.lab
  set T := B.firstTime {pt ℓ} with hT
  have hrun : ∀ v ∈ I, (B.byLabel ℓ).run v = B.run (T * v) := fun v hv => N48_3Fin.part_run B ⟨T0.le, T1.le⟩ hv
  have hTm : ∀ {r : ℝ}, r ∈ I → T * r ∈ I := fun {r} hr => ⟨mul_nonneg T0.le hr.1, (mul_le_mul T1.le hr.2 hr.1 zero_le_one).trans_eq (mul_one 1)⟩
  obtain ⟨sm, hs, gm⟩ := at_time S.sites S.geo S.walls K (S.at_lb S.mark)
  rw [S.lb_m] at hs
  have hsy : ∀ s : I, (1 : ℝ) - (unitInterval.symm s : I) = s := fun s => sub_sub_cancel _ _
  have hTs : T = e (unitInterval.symm sm) := by
    obtain ⟨r, hr⟩ := e.surjective ⟨T, T0.le, T1.le⟩
    have h1 := he r
    rw [hr, show B.run ((⟨T, T0.le, T1.le⟩ : I) : ℝ) = pt ℓ from T2] at h1
    have h2 : A₀.run (1 - r) = pt (-ℓ⁻¹) := by rw [← exch_pt (N43_5Fin.ne_zero_of_H S.lab), h1, exch_exch]
    have h3 : (1 : ℝ) - r ∈ A₀.times (pt (-ℓ⁻¹)) := ⟨(unitInterval.symm r).2, h2⟩
    rw [hs] at h3
    have h4 : unitInterval.symm sm = r := Subtype.ext (by
      show (1 : ℝ) - sm = r
      rw [← mem_singleton_iff.1 h3]; exact sub_sub_cancel _ _)
    rw [h4, hr]
  have hsm : sm < 1 := by
    refine lt_of_le_of_ne unitInterval.le_one' fun h => ?_
    have h1 : (sm : ℝ) ∈ A₀.times (pt (-ℓ⁻¹)) := by rw [hs]; rfl
    have h2 := h1.2
    rw [h] at h2
    exact OnePoint.infty_ne_coe _ (K.finish.symm.trans h2)
  have key : ∀ x : I, T * ((e (unitInterval.symm x) : ℝ) / T) = e (unitInterval.symm x) := fun x => mul_div_cancel₀ _ T0.ne'
  refine ⟨g, fun r => (e (unitInterval.symm r) : ℝ) / T, sm, K,
    (continuous_subtype_val.comp (e.continuous.comp unitInterval.continuous_symm)).div_const T, fun x y hxy => ?_, gm, hsm, fun x hx => ?_, fun r hr => ?_⟩
  · exact div_lt_div_of_pos_right (show (e (unitInterval.symm y) : ℝ) < e (unitInterval.symm x) from
      e.strictMono (unitInterval.symm_lt_symm.2 hxy)) T0
  · have h1 : (e (unitInterval.symm x) : ℝ) / T ∈ I := by
      refine ⟨div_nonneg (e _).2.1 T0.le, (div_le_one T0).2 ?_⟩
      rw [hTs]
      exact e.monotone (unitInterval.symm_le_symm.2 hx)
    refine ⟨h1, ?_⟩
    rw [hrun _ h1, key, he, hsy]
  · refine ⟨unitInterval.symm (e.symm ⟨T * r, hTm hr⟩), ?_, ?_⟩
    · have h1 : (⟨T * r, hTm hr⟩ : I) ≤ e (unitInterval.symm sm) := by
        show T * r ≤ (e (unitInterval.symm sm) : ℝ)
        rw [← hTs]; exact mul_le_of_le_one_right T0.le hr.2
      have h2 := e.symm.monotone h1
      rw [e.symm_apply_apply] at h2
      have h3 := unitInterval.symm_le_symm.2 h2
      rwa [unitInterval.symm_symm] at h3
    · show (e (unitInterval.symm (unitInterval.symm (e.symm ⟨T * r, hTm hr⟩))) : ℝ) / T = r
      rw [unitInterval.symm_symm, e.apply_symm_apply]
      exact mul_div_cancel_left₀ r T0.ne'

/-- **The times of the marks on the piece.** -/
theorem marks : ∃ t : ℕ → ℝ,
    (∀ a ∈ Jm q c i m l, t a ∈ I ∧ ∀ r ∈ I, (B.byLabel ℓ).run r = pt (lb l (q i) (q a)) ↔ r = t a) ∧
    (∀ a ∈ Jm q c i m l, ∀ b ∈ Jm q c i m l, t a < t b ↔ c.through (q b) < c.through (q a)) ∧ I ⊆ closure (t '' Jm q c i m l) := by
  obtain ⟨g, φ, sm, K, φc, φa, gm, hsm, h1, h2⟩ := S.clk
  set A₀ := l.traversalOf (q i) (c.side (q i) .right) with hA₀
  have hat : ∀ a : ℕ, ∃ s : I, q a ∈ points (l.window (q i)) → A₀.times (pt (-(lb l (q i) (q a))⁻¹)) = {(s : ℝ)} ∧ (g s : ℝ) = um c (q i) (q a) :=
    fun a => by
      by_cases ha : q a ∈ points (l.window (q i))
      · obtain ⟨s, h3⟩ := at_time S.sites S.geo S.walls K (S.at_lb ha)
        exact ⟨s, fun _ => h3⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose s hs using hat
  have lt_iff : ∀ {a b : ℕ} {x y : I}, q a ∈ points (l.window (q i)) → q b ∈ points (l.window (q i)) → (g x : ℝ) = um c (q i) (q a) →
      (g y : ℝ) = um c (q i) (q b) → (x < y ↔ c.through (q a) < c.through (q b)) := fun {a b x y} ha hb hx hy => by
    rw [← K.mono.lt_iff_lt, ← Subtype.coe_lt_coe, hx, hy]
    unfold um
    rw [usr_lt_iff (sub_nonneg.2 (later S.sites S.geo S.walls ha).le) (sub_nonneg.2 (later S.sites S.geo S.walls hb).le)]
    exact sub_lt_sub_iff_right _
  have hsm' : ∀ a ∈ Jm q c i m l, sm < s a := fun a ha => (lt_iff S.mark ha.1 gm (hs a ha.1).2).2 ha.2
  refine ⟨fun a => φ (s a), fun a ha => ⟨(h1 _ (hsm' a ha).le).1, fun r hr => ?_⟩, fun a ha b hb => ?_, fun r hr => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h2 r hr
    rw [(h1 x hx).2, φa.injective.eq_iff]
    have h0 := N43_5Fin.ne_zero_of_H (lb_spec S.ext ha.1).1
    have h3 : (x : ℝ) ∈ A₀.times (pt (-(lb l (q i) (q a))⁻¹)) ↔ (x : ℝ) = s a := by rw [(hs a ha.1).1]; rfl
    rw [Subtype.ext_iff, ← h3]
    constructor
    · intro h
      exact ⟨x.2, by rw [← exch_pt h0, ← h, exch_exch]⟩
    · intro h
      rw [h.2, ← exch_pt h0, exch_exch]
  · rw [φa.lt_iff_gt]
    exact lt_iff hb.1 ha.1 (hs b hb.1).2 (hs a ha.1).2
  · obtain ⟨x, hx, rfl⟩ := h2 r hr
    have hd : Dense {s : I | ∃ n y, N36_2Fin.At l (q i) (q n) y ∧ (s : ℝ) ∈ A₀.times (pt y)} := by
      refine Subtype.dense_iff.2 ((mark_times S.geo K).trans (closure_mono ?_))
      rintro t ⟨n, y, h3, h4⟩
      exact ⟨⟨t, h4.1⟩, ⟨n, y, h3, h4⟩, rfl⟩
    have hx' : x ∈ closure (Ioi sm) := by
      rw [closure_Ioi' (a := sm) ⟨1, hsm⟩]; exact hx
    have h3 : x ∈ closure (Ioi sm ∩ {s : I | ∃ n y, N36_2Fin.At l (q i) (q n) y ∧ (s : ℝ) ∈ A₀.times (pt y)}) :=
      closure_minimal (hd.open_subset_closure_inter isOpen_Ioi) isClosed_closure hx'
    refine closure_mono ?_ (image_closure_subset_closure_image φc ⟨x, h3, rfl⟩)
    rintro _ ⟨y, ⟨hy, n, w, h4, h5⟩, rfl⟩
    have hn := N36_2Fin.at_mem h4 K
    have e1 : w = -(lb l (q i) (q n))⁻¹ := N36_2Fin.mark_uniq K (S.at_lb hn) h4
    rw [e1, (hs n hn).1] at h5
    have e2 : y = s n := Subtype.ext h5
    exact ⟨n, ⟨hn, (lt_iff S.mark hn gm (hs n hn).2).1 (e2 ▸ hy)⟩, by rw [e2]⟩

end Sc

/-- **The order of the marks after `m` determines the piece.** -/
theorem piece_eq (S : Sc k q u L R c i m l B ℓ) (S₁ : Sc k q u L₁ R₁ c₁ i m l B₁ ℓ)
    (h1 : ∀ a, q a ∈ points (l.window (q i)) → (c.through (q m) < c.through (q a) ↔ c₁.through (q m) < c₁.through (q a)))
    (h2 : ∀ a ∈ Jm q c i m l, ∀ b ∈ Jm q c i m l, (c.through (q b) < c.through (q a) ↔ c₁.through (q b) < c₁.through (q a))) :
    B.byLabel ℓ = B₁.byLabel ℓ := by
  obtain ⟨t, a1, a2, a3⟩ := S.marks
  obtain ⟨t', b1, b2, b3⟩ := S₁.marks
  have hJ : Jm q c₁ i m l = Jm q c i m l := by
    ext a; exact and_congr_right fun h => (h1 a h).symm
  rw [hJ] at b1 b2 b3
  obtain ⟨a₀, ha₀⟩ : (Jm q c i m l).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.1 hn, image_empty, closure_empty] at a3
    exact a3 (show (0:ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
  set π' : ℕ → ℕ := fun a => if a ∈ Jm q c i m l then a else a₀ with hπ
  have hπm : ∀ a, π' a ∈ Jm q c i m l := fun a => by
    rw [hπ]; beta_reduce; split_ifs with h
    · exact h
    · exact ha₀
  have hr : ∀ f : ℕ → ℝ, range (f ∘ π') = f '' Jm q c i m l := fun f => by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, hπm a, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, by show f (if _ then _ else _) = _; rw [ite_eq_left ha]⟩
  refine N44_1Fin.Cod.curve_eq (t := t ∘ π') (s := t' ∘ π') (fun a => (a1 _ (hπm a)).1) (fun a => (b1 _ (hπm a)).1) (by rwa [hr]) (by rwa [hr])
    (fun a b => ?_) fun a => ?_
  · exact (a2 _ (hπm a) _ (hπm b)).trans ((h2 _ (hπm a) _ (hπm b)).trans (b2 _ (hπm a) _ (hπm b)).symm)
  · exact ((a1 _ (hπm a)).2 _ (a1 _ (hπm a)).1).2 rfl |>.trans (((b1 _ (hπm a)).2 _ (b1 _ (hπm a)).1).2 rfl).symm

/-- A mark off the disk is before all points of the disk or after them. -/
theorem off_lt (G : Geo k q L R c) (hS : Sites q u) (hl : l.atWalls k (wls (L i) (R i)) .right) {a b b' : ℕ} (ha : q a ∉ points (l.window (q i)))
    (hb : q b ∈ points (l.window (q i))) (hb' : q b' ∈ points (l.window (q i))) :
    c.through (q a) < c.through (q b) ↔ c.through (q a) < c.through (q b') := by
  obtain ⟨_, _, W, F, _, _⟩ := G.world
  have h1 : ∀ n, c.η (c.through (q n)) = q n := fun n => F.thru.val _ (mem_range_self n)
  rcases N36_2Fin.Fie.cut W hS.dy F (mem_range_self i) (N36_2Fin.Fie.blk_of G hl) (mem_range_self a) ha with h | h
  · exact ⟨fun _ => h _ (by rw [h1]; exact hb'), fun _ => h _ (by rw [h1]; exact hb)⟩
  · exact ⟨fun h2 => absurd h2 (h _ (by rw [h1]; exact hb)).not_gt, fun h2 => absurd h2 (h _ (by rw [h1]; exact hb')).not_gt⟩

/-- **The piece determines the order of the marks after `m`**, with the order of the marks off the disk. -/
theorem order_eq (S : Sc k q u L R c i m l B ℓ) (S₁ : Sc k q u L₁ R₁ c₁ i m l B₁ ℓ) (hA : B.byLabel ℓ = B₁.byLabel ℓ)
    {j : ℕ} (hj : q j ∈ points (l.window (q i)))
    (hE : ∀ a b, q a ∉ points (l.window (q i)) → (q b ∉ points (l.window (q i)) ∨ b = j) →
      (c.through (q a) < c.through (q b) ↔ c₁.through (q a) < c₁.through (q b))) (a b : ℕ) :
    c.through (q m) < c.through (q a) ∧ c.through (q a) < c.through (q b) ↔
      c₁.through (q m) < c₁.through (q a) ∧ c₁.through (q a) < c₁.through (q b) := by
  have inj : ∀ {L' R' : ℕ → Ray} {d : Contour}, Geo k q L' R' d → ∀ n n', q n ≠ q n' → d.through (q n) ≠ d.through (q n') := fun G n n' h e => by
    obtain ⟨_, _, _, F, _, _⟩ := G.world
    exact h (by rw [← F.thru.val _ (mem_range_self n), e, F.thru.val _ (mem_range_self n')])
  -- the marks of the disk after `m`
  have h1 : ∀ a, q a ∈ points (l.window (q i)) → (c.through (q m) < c.through (q a) ↔ c₁.through (q m) < c₁.through (q a)) := by
    have key : ∀ {L' R' : ℕ → Ray} {d : Contour} {B' : Curve}, Sc k q u L' R' d i m l B' ℓ → ∀ a, q a ∈ points (l.window (q i)) →
        (d.through (q m) < d.through (q a) ↔ q a ≠ q m ∧ pt (lb l (q i) (q a)) ∈ (B'.byLabel ℓ).trace) := fun {L' R' d B'} S' a ha => by
      have h2 := S'.off_iff (lb_spec S'.ext ha).1
      have h3 : localCoord (l.chartAt (q i)) (-(lb l (q i) (q a))⁻¹) = q a := by
        have h4 := S'.at_lb ha
        exact OnePoint.coe_injective ((S'.at_pt h4.1).symm.trans h4.2)
      obtain ⟨_, _, _, F, _, _⟩ := S'.geo.world
      have h5 : q a ∈ d.η '' Ici (d.through (q m)) ↔ d.through (q m) ≤ d.through (q a) :=
        ⟨fun ⟨r, hr, e⟩ => by rw [← F.once _ (mem_range_self a) r e]; exact hr, fun h => ⟨_, h, F.thru.val _ (mem_range_self a)⟩⟩
      rw [h3, left_eq S'.geo S'.sites m, mem_compl_iff, not_iff_not, h5] at h2
      rw [h2]
      exact ⟨fun h => ⟨fun e => h.ne (by rw [e]), h.le⟩, fun h => lt_of_le_of_ne h.2 (inj S'.geo _ _ h.1.symm)⟩
    intro a ha
    rw [key S a ha, key S₁ a ha, hA]
  obtain ⟨t, a1, a2, -⟩ := S.marks
  obtain ⟨t', b1, b2, -⟩ := S₁.marks
  have hJ : Jm q c₁ i m l = Jm q c i m l := by
    ext a; exact and_congr_right fun h => (h1 a h).symm
  rw [hJ, ← hA] at b1
  rw [hJ] at b2
  have ht : ∀ a ∈ Jm q c i m l, t a = t' a := fun a ha => ((b1 a ha).2 _ (a1 a ha).1).1 (((a1 a ha).2 _ (a1 a ha).1).2 rfl)
  have h2 : ∀ a, c.through (q m) < c.through (q a) ↔ c₁.through (q m) < c₁.through (q a) := fun a => by
    by_cases ha : q a ∈ points (l.window (q i))
    · exact h1 a ha
    · have h3 := (off_lt S.geo S.sites S.walls ha S.mark hj).trans ((hE a j ha (.inr rfl)).trans (off_lt S₁.geo S₁.sites S₁.walls ha S₁.mark hj).symm)
      have hne : q m ≠ q a := fun e => ha (e ▸ S.mark)
      have e1 := inj S.geo _ _ hne
      have e2 := inj S₁.geo _ _ hne
      constructor
      · intro h; exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (h3.2 h') h.not_gt) e2
      · intro h; exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (h3.1 h') h.not_gt) e1
  have h3 : ∀ a b, c.through (q m) < c.through (q a) → c.through (q m) < c.through (q b) →
      (c.through (q a) < c.through (q b) ↔ c₁.through (q a) < c₁.through (q b)) := fun a b ha hb => by
    by_cases ha' : q a ∈ points (l.window (q i))
    · by_cases hb' : q b ∈ points (l.window (q i))
      · rw [← a2 b ⟨hb', hb⟩ a ⟨ha', ha⟩, ← b2 b ⟨hb', hb⟩ a ⟨ha', ha⟩, ht b ⟨hb', hb⟩, ht a ⟨ha', ha⟩]
      · have h4 := (off_lt S.geo S.sites S.walls hb' ha' hj).trans ((hE b j hb' (.inr rfl)).trans (off_lt S₁.geo S₁.sites S₁.walls hb' ha' hj).symm)
        have hne : q a ≠ q b := fun e => hb' (e ▸ ha')
        constructor
        · intro h; exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (h4.2 h') h.not_gt) (inj S₁.geo _ _ hne)
        · intro h; exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (h4.1 h') h.not_gt) (inj S.geo _ _ hne)
    · by_cases hb' : q b ∈ points (l.window (q i))
      · exact (off_lt S.geo S.sites S.walls ha' hb' hj).trans ((hE a j ha' (.inr rfl)).trans (off_lt S₁.geo S₁.sites S₁.walls ha' hb' hj).symm)
      · exact hE a b ha' (.inl hb')
  constructor
  · rintro ⟨h4, h5⟩; exact ⟨(h2 a).1 h4, (h3 a b h4 (h4.trans h5)).1 h5⟩
  · rintro ⟨h4, h5⟩
    exact ⟨(h2 a).2 h4, (h3 a b ((h2 a).2 h4) ((h2 b).2 (h4.trans h5))).2 h5⟩

end IGBlueprint.Lib.N48_2Fin
