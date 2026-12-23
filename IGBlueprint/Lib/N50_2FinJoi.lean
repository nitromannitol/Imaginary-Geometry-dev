import IGBlueprint.Lib.N50_2FinJon
import IGBlueprint.Lib.N57_2FinGlw

/-!
# Node 50.2: two bands which meet at a cut

`Jn`: the curve `X` is `X₁`, then `X₂`; each bank of `Z` is the bank of `Z₂`, then the bank of `Z₁`; the two closed bands meet at the cut only.
`pre_join`: then `Z` are banks of `X`, and their disks are the disks of the two bands. `join_ordered`: the complement is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (Rest fmem first_inj cut_first cutI)

local notation "I" => unitInterval

/-- Two bands which meet at a cut. -/
structure Jn (Z Z₁ Z₂ : BankPair) (G₁ G₂ : Set Chamber) (X X₁ X₂ : Curve) (a : ℝ) (τ₁ τ₂ : ℝ → ℝ) (σ : Side → ℝ) : Prop where
  one : Prt Z Z₁ G₁ X X₁ 0 a τ₁ σ (fun _ => 1)
  two : Prt Z Z₂ G₂ X X₂ a 1 τ₂ (fun _ => 0) σ
  cut : Cut X.run a
  at_ : ∀ s, (Z s).run (σ s) = X.run a
  meet : Z₁.closed ∩ Z₂.closed ⊆ {X.run a}

namespace Jn
variable {Z Z₁ Z₂ : BankPair} {G₁ G₂ : Set Chamber} {X X₁ X₂ : Curve} {a : ℝ} {τ₁ τ₂ : ℝ → ℝ} {σ : Side → ℝ}
  (h : Jn Z Z₁ Z₂ G₁ G₂ X X₁ X₂ a τ₁ τ₂ σ) {w x y : Sph} {s : Side} {C B : Chamber}
include h

theorem mem1 (s : Side) : X.run a ∈ (Z₁ s).trace := by
  obtain ⟨ρ, p⟩ := h.one.bank s
  rw [p.rest.trace, ← h.at_ s]; exact ⟨σ s, p.rest.memA, rfl⟩

theorem mem2 (s : Side) : X.run a ∈ (Z₂ s).trace := by
  obtain ⟨ρ, p⟩ := h.two.bank s
  rw [p.rest.trace, ← h.at_ s]; exact ⟨σ s, p.rest.memB, rfl⟩

theorem con1 : X.run a ∈ Z₁.contacts := ⟨h.mem1 _, h.mem1 _⟩
theorem con2 : X.run a ∈ Z₂.contacts := ⟨h.mem2 _, h.mem2 _⟩

theorem only (h1 : w ∈ Z₁.closed) (h2 : w ∈ Z₂.closed) : w = X.run a := h.meet ⟨h1, h2⟩

theorem cl1 (hw : w ∈ (Z₁ s).trace) : w ∈ Z₁.closed := walk_closed s hw
theorem cl2 (hw : w ∈ (Z₂ s).trace) : w ∈ Z₂.closed := walk_closed s hw

theorem split (hw : w ∈ (Z s).trace) : w ∈ (Z₁ s).trace ∨ w ∈ (Z₂ s).trace := by
  obtain ⟨ρ, p⟩ := h.one.bank s
  obtain ⟨ρ', p'⟩ := h.two.bank s
  obtain ⟨t, ht, rfl⟩ := hw
  rcases le_total (σ s) t with h1 | h1
  · left; rw [p.rest.trace]; exact ⟨t, ⟨h1, ht.2⟩, rfl⟩
  · right; rw [p'.rest.trace]; exact ⟨t, ⟨ht.1, h1⟩, rfl⟩

theorem splitX (hw : w ∈ X.trace) : w ∈ X₁.trace ∨ w ∈ X₂.trace := by
  obtain ⟨t, ht, rfl⟩ := hw
  rcases le_total t a with h1 | h1
  · left; rw [h.one.path.rest.trace]; exact ⟨t, ⟨ht.1, h1⟩, rfl⟩
  · right; rw [h.two.path.rest.trace]; exact ⟨t, ⟨h1, ht.2⟩, rfl⟩

theorem simple (s : Side) : (Z s).Simple := by
  obtain ⟨ρ, p⟩ := h.one.bank s
  obtain ⟨ρ', p'⟩ := h.two.bank s
  have i1 : InjOn (Z s).run (Icc (σ s) 1) := fun x hx y hy e => by
    refine p.rest.mono.injOn hx hy ((h.one.pre.walk s).1 (p.rest.mem hx) (p.rest.mem hy) ?_)
    rw [p.rest.run x hx, p.rest.run y hy, e]
  have i2 : InjOn (Z s).run (Icc 0 (σ s)) := fun x hx y hy e => by
    refine p'.rest.mono.injOn hx hy ((h.two.pre.walk s).1 (p'.rest.mem hx) (p'.rest.mem hy) ?_)
    rw [p'.rest.run x hx, p'.rest.run y hy, e]
  have key : ∀ x ∈ Icc 0 (σ s), ∀ y ∈ Icc (σ s) 1, (Z s).run x = (Z s).run y → x = y := fun x hx y hy e => by
    have h1 : (Z s).run y ∈ Z₁.closed := h.cl1 (s := s) (by rw [p.rest.trace]; exact ⟨y, hy, rfl⟩)
    have h2 : (Z s).run x ∈ Z₂.closed := h.cl2 (s := s) (by rw [p'.rest.trace]; exact ⟨x, hx, rfl⟩)
    have h3 := h.only h1 (e ▸ h2)
    rw [i1 hy p.rest.memA (h3.trans (h.at_ s).symm), i2 hx p'.rest.memB ((e.trans h3).trans (h.at_ s).symm)]
  intro x hx y hy e
  rcases le_total x (σ s) with h1 | h1 <;> rcases le_total y (σ s) with h2 | h2
  · exact i2 ⟨hx.1, h1⟩ ⟨hy.1, h2⟩ e
  · exact key x ⟨hx.1, h1⟩ y ⟨h2, hy.2⟩ e
  · exact (key y ⟨hy.1, h2⟩ x ⟨h1, hx.2⟩ e.symm).symm
  · exact i1 ⟨h1, hx.2⟩ ⟨h2, hy.2⟩ e

theorem contacts : Z.contacts = Z₁.contacts ∪ Z₂.contacts := by
  refine Subset.antisymm (fun w hw => ?_) (union_subset h.one.csub h.two.csub)
  rcases h.split hw.1 with h1 | h1 <;> rcases h.split hw.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rw [h.only (h.cl1 h1) (h.cl2 h2)]; exact Or.inl h.con1
  · rw [h.only (h.cl1 h2) (h.cl2 h1)]; exact Or.inl h.con1
  · exact Or.inr ⟨h1, h2⟩

/-- A point of the first band and a point of the second band are ordered on the banks. -/
theorem prec21 (hx : x ∈ (Z₂ s).trace) (hy : y ∈ (Z₁ s).trace) : (Z s).precedes x y :=
  ⟨h.two.tsub hx, h.one.tsub hy, (h.two.bmem hx).2.trans (h.one.bmem hy).1⟩

theorem prec12 (hx : x ∈ (Z₁ s).trace) (hy : y ∈ (Z₂ s).trace) (hp : (Z s).precedes x y) : x = X.run a ∧ y = X.run a := by
  have h1 := le_antisymm (hp.2.2.trans (h.two.bmem hy).2) (h.one.bmem hx).1
  have h2 := le_antisymm (h.two.bmem hy).2 ((h.one.bmem hx).1.trans hp.2.2)
  have h3 : (Z s).firstTime {X.run a} = σ s := by
    obtain ⟨ρ, p⟩ := h.one.bank s
    rw [← h.at_ s, N15_1.firstTime_run (h.simple s) (p.rest.sub p.rest.memA)]
  exact ⟨first_inj hp.1 (h.one.tsub (h.mem1 s)) (h1.trans h3.symm), first_inj hp.2.1 (h.one.tsub (h.mem1 s)) (h2.trans h3.symm)⟩

theorem runs1 (hw : w ∈ X₁.trace) (hn : w ≠ X.run a) : X.times w ⊆ Icc 0 a := fun t ht => by
  rw [h.one.path.rest.trace] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  refine ⟨ht.1.1, not_lt.1 fun h1 => hn ?_⟩
  rw [(h.cut.2 u hu t ⟨h1.le, ht.1.2⟩ ht.2.symm).1]

theorem runs2 (hw : w ∈ X₂.trace) (hn : w ≠ X.run a) : X.times w ⊆ Icc a 1 := fun t ht => by
  rw [h.two.path.rest.trace] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  refine ⟨not_lt.1 fun h1 => hn ?_, ht.1.2⟩
  rw [(h.cut.2 t ⟨ht.1.1, h1.le⟩ u hu ht.2).2]

theorem onceA : X.times (X.run a) = {a} := by
  refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨cutI h.cut, rfl⟩)
  have ha : a ∈ Icc 0 a := ⟨h.cut.1.1.le, le_rfl⟩
  have ha' : a ∈ Icc a 1 := ⟨le_rfl, h.cut.1.2.le⟩
  rcases le_total t a with h1 | h1
  · exact (h.cut.2 t ⟨ht.1.1, h1⟩ a ha' ht.2).1
  · exact (h.cut.2 a ha t ⟨h1, ht.1.2⟩ ht.2.symm).2

/-- A disk of the first band and a disk of the second band. -/
theorem prior12 (hC : C ∈ G₁) (hB : B ∈ G₂) : C.prior B X ∧ (Z .left).precedes B.enter C.leave ∧ ¬ B.prior C X ∧
    ¬ (Z .left).precedes C.enter B.leave := by
  refine ⟨(h.one.last hC).2.2.trans (h.two.first hB).2.1, h.prec21 (contact_on _ (h.two.ends hB).1) (contact_on _ (h.one.ends hC).2.1), fun h1 => ?_,
    fun h1 => ?_⟩
  · have h2 : B.last X ≤ C.first X := h1
    linarith [(h.one.first hC).2.2, (h.two.first hB).2.1, h.two.lt hB]
  · obtain ⟨e1, e2⟩ := h.prec12 (contact_on _ (h.one.ends hC).1) (contact_on _ (h.two.ends hB).2.1) h1
    have h2 := h.one.lt hC
    unfold Chamber.first at h2
    rw [e1, cut_first h.cut] at h2
    exact absurd h2 (not_lt.2 (h.one.last hC).2.2)

/-- **The joined banks are banks of the joined curve.** -/
theorem pre : Pre Z (G₁ ∪ G₂) X where
  walk s := by
    obtain ⟨ρ, p⟩ := h.one.bank s
    obtain ⟨ρ', p'⟩ := h.two.bank s
    refine ⟨h.simple s, ?_, ?_⟩
    · show (Z s).run 0 = X.run 1
      rw [← p'.rest.start, ← h.two.path.rest.finish]; exact (h.two.pre.walk s).2.1
    · show (Z s).run 1 = X.run 0
      rw [← p.rest.finish, ← h.one.path.rest.start]; exact (h.one.pre.walk s).2.2
  order x hx y hy := by
    rw [h.contacts] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [← h.one.prec hx.1 hy.1, ← h.one.prec hx.2 hy.2]; exact h.one.pre.order x hx y hy
    · constructor <;> intro hp
      · obtain ⟨rfl, rfl⟩ := h.prec12 hx.1 hy.1 hp; exact h.prec21 h.con2.2 h.con1.2
      · obtain ⟨rfl, rfl⟩ := h.prec12 hx.2 hy.2 hp; exact h.prec21 h.con2.1 h.con1.1
    · exact ⟨fun _ => h.prec21 hx.2 hy.2, fun _ => h.prec21 hx.1 hy.1⟩
    · rw [← h.two.prec hx.1 hy.1, ← h.two.prec hx.2 hy.2]; exact h.two.pre.order x hx y hy
  thin c hc hs := by
    rw [h.contacts] at hs
    have cc : ∀ Y : BankPair, IsClosed Y.contacts := fun Y => (N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)
    -- a point which is not the cut has a small piece in one of the two sets
    have key : ∀ (Y Y' : BankPair), c.trace ⊆ Y.contacts ∪ Y'.contacts → (∀ d : Curve, d.Simple → ¬ d.trace ⊆ Y.contacts) →
        ∀ t ∈ Ioo (0:ℝ) 1, c.run t ∉ Y'.contacts → False := fun Y Y' h1 h2 t ht hn => by
      have ho : IsOpen (c.run ⁻¹' (Y'.contacts)ᶜ) := (cc Y').isOpen_compl.preimage (N17_2Window.continuous_run c)
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho t hn
      have hlt : t < min (t + ε / 2) 1 := lt_min (by linarith) ht.2
      obtain ⟨ρ, hρ⟩ := N57_2Fin.exists_rest (N57_2Fin.simple_move hc) ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans hlt.le, min_le_right _ _⟩ hlt
      refine h2 _ (hρ.simple hc) fun w hw => ?_
      rw [hρ.trace] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      refine (h1 ⟨u, ⟨ht.1.le.trans hu.1, hu.2.trans (min_le_right _ _)⟩, rfl⟩).resolve_right (hb ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
      linarith [hu.2.trans (min_le_left _ _)]
    have hall : ∀ t ∈ Ioo (0:ℝ) 1, c.run t = X.run a := fun t ht => by
      have a1 : c.run t ∈ Z₂.contacts := by_contra fun hn => key Z₁ Z₂ hs h.one.pre.thin t ht hn
      have a2 : c.run t ∈ Z₁.contacts := by_contra fun hn => key Z₂ Z₁ (by rwa [union_comm]) h.two.pre.thin t ht hn
      exact h.only (h.cl1 a2.1) (h.cl2 a1.1)
    have e1 := hall (1/3) ⟨by norm_num, by norm_num⟩
    have e2 := hall (1/2) ⟨by norm_num, by norm_num⟩
    have := hc (show (1/3:ℝ) ∈ I from ⟨by norm_num, by norm_num⟩) (show (1/2:ℝ) ∈ I from ⟨by norm_num, by norm_num⟩) (e1.trans e2.symm)
    norm_num at this
  edge s w hw := by
    have hn := hw.2
    rw [h.contacts] at hn
    have hac1 : ∀ C ∈ G₁, w ∈ (Z.across C s).openTrace → w ∈ (Z₁ s).trace := fun C hC h1 => by
      rw [← h.one.across hC] at h1; exact across_sub (h.one.pre.fit hC) (open_sub _ h1)
    have hac2 : ∀ C ∈ G₂, w ∈ (Z.across C s).openTrace → w ∈ (Z₂ s).trace := fun C hC h1 => by
      rw [← h.two.across hC] at h1; exact across_sub (h.two.pre.fit hC) (open_sub _ h1)
    have hx : ¬ (w ∈ (Z₁ s).trace ∧ w ∈ (Z₂ s).trace) := fun h1 => hn (by rw [h.only (h.cl1 h1.1) (h.cl2 h1.2)]; exact Or.inl h.con1)
    rcases h.split hw.1 with h1 | h1
    · obtain ⟨C, hC, h2, h3⟩ := h.one.edge h1 fun h => hn (Or.inl h)
      refine ⟨C, ⟨Or.inl hC, h2⟩, fun B hB => ?_⟩
      rcases hB.1 with hB1 | hB1
      · exact h3 B hB1 hB.2
      · exact absurd ⟨h1, hac2 B hB1 hB.2⟩ hx
    · obtain ⟨C, hC, h2, h3⟩ := h.two.edge h1 fun h => hn (Or.inr h)
      refine ⟨C, ⟨Or.inr hC, h2⟩, fun B hB => ?_⟩
      rcases hB.1 with hB1 | hB1
      · exact absurd ⟨hac1 B hB1 hB.2, h1⟩ hx
      · exact h3 B hB1 hB.2
  apart C hC B hB hne := by
    have key : ∀ C ∈ G₁, ∀ B ∈ G₂, Disjoint C.U B.U := fun C hC B hB => disjoint_left.2 fun w h1 h2 => by
      have hC' := h.one.pre.fit hC
      have hB' := h.two.pre.fit hB
      have e : ∀ v, v ∈ C.U → v ∈ B.U → v = X.run a := fun v h1 h2 =>
        h.only (disk_closed hC' (subset_closure h1)) (disk_closed hB' (subset_closure h2))
      obtain ⟨-, -, -, f, ⟨⟨⟨hU, -, -⟩, hi⟩, -⟩⟩ := hC'
      obtain ⟨-, -, -, f', ⟨⟨⟨hV, -, -⟩, -⟩, -⟩⟩ := hB'
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hU.1.2.2.1.surjOn h1
      have hc : ContinuousOn (fun z : ℂ => f (pt z)) H := hU.2.comp OnePoint.continuous_coe.continuousOn fun z hz => subset_closure ⟨z, hz, rfl⟩
      have ho : IsOpen (H ∩ (fun z : ℂ => f (pt z)) ⁻¹' B.U) :=
        hc.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im) hV.1.2.1.1
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho z ⟨hz, h2⟩
      have h3 : z + ((ε / 2 : ℝ) : ℂ) ∈ H ∩ (fun z : ℂ => f (pt z)) ⁻¹' B.U := hb (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
      have h4 := (e _ h1 h2).trans (e _ (hU.1.2.2.1.mapsTo ⟨_, h3.1, rfl⟩) h3.2).symm
      have h5 := OnePoint.coe_injective (hi (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨_, h3.1, rfl⟩) h4)
      have h6 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination -h5
      exact absurd (Complex.ofReal_eq_zero.1 h6) (by positivity)
    rcases hC with hC | hC <;> rcases hB with hB | hB
    · exact h.one.pre.apart C hC B hB hne
    · exact key C hC B hB
    · exact (key B hB C hC).symm
    · exact h.two.pre.apart C hC B hB hne
  tiled := by
    refine ⟨fun C hC => hC.elim h.one.covered h.two.covered, fun C hC B hB hne => ?_, fun u v hu huv hv => ?_⟩
    · rcases hC with hC | hC <;> rcases hB with hB | hB
      · exact (h.one.prior hC hB hne).2
      · exact Or.inl (h.prior12 hC hB).1
      · exact Or.inr (h.prior12 hB hC).1
      · exact (h.two.prior hC hB hne).2
    · rcases lt_or_ge u a with h1 | h1
      · obtain ⟨C, hC, r, hr, hr'⟩ := h.one.dense (u := u) (v := min v a) ⟨hu, h1.le⟩ ⟨hu.trans (lt_min huv h1).le, min_le_right _ _⟩ (lt_min huv h1)
        exact ⟨C, Or.inl hC, r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, hr'⟩
      · obtain ⟨C, hC, r, hr⟩ := h.two.dense (u := u) (v := v) ⟨h1, huv.le.trans hv⟩ ⟨h1.trans huv.le, hv⟩ huv
        exact ⟨C, Or.inr hC, r, hr⟩
  back s := by
    refine ⟨fun w hw => (h.split hw).elim (fun h1 => h.one.path.sub (h.one.onX h1)) fun h1 => h.two.path.sub (h.two.onX h1), fun x hx y hy => ?_⟩
    rcases h.split hx with hx | hx <;> rcases h.split hy with hy | hy
    · exact h.one.back hx hy
    · constructor <;> intro hp
      · obtain ⟨rfl, rfl⟩ := h.prec12 hx hy hp
        exact (h.one.back (h.mem1 s) (h.mem1 s)).1 hp
      · have h1 := (h.one.path.mem _ (h.one.onX hx)).2
        have h2 := (h.two.path.mem _ (h.two.onX hy)).1
        have e1 := le_antisymm (hp.2.2.trans h1) h2
        have e2 := le_antisymm h1 (h2.trans hp.2.2)
        have ey := first_inj hp.1 ⟨a, cutI h.cut, rfl⟩ (e1.trans (cut_first h.cut).symm)
        have ex := first_inj hp.2.1 ⟨a, cutI h.cut, rfl⟩ (e2.trans (cut_first h.cut).symm)
        rw [ex, ey]; exact h.prec21 (h.mem2 s) (h.mem1 s)
    · exact ⟨fun _ => ⟨h.one.path.sub (h.one.onX hy), h.two.path.sub (h.two.onX hx),
        (h.one.path.mem _ (h.one.onX hy)).2.trans (h.two.path.mem _ (h.two.onX hx)).1⟩, fun _ => h.prec21 hx hy⟩
    · exact h.two.back hx hy
  prior C hC B hB hne := by
    rcases hC with hC | hC <;> rcases hB with hB | hB
    · exact (h.one.prior hC hB hne).1
    · exact iff_of_true (h.prior12 hC hB).1 (h.prior12 hC hB).2.1
    · exact iff_of_false (h.prior12 hB hC).2.2.1 (h.prior12 hB hC).2.2.2
    · exact (h.two.prior hC hB hne).1
  once w hw := by
    by_cases hn : w = X.run a
    · rw [hn]; unfold Curve.visits; rw [h.onceA, encard_singleton]
    rw [h.contacts] at hw
    rcases hw with hw | hw
    · exact h.one.once hw (h.runs1 (h.one.onX hw.1) hn)
    · exact h.two.once hw (h.runs2 (h.two.onX hw.1) hn)
  inside w hw := by
    have hn := hw.2
    rw [h.contacts] at hn
    have hna : w ≠ X.run a := fun e => hn (e ▸ Or.inl h.con1)
    have hx : ∀ C ∈ G₁, ∀ B ∈ G₂, ¬ (w ∈ closure C.U ∧ w ∈ closure B.U) := fun C hC B hB h1 =>
      hna (h.only (disk_closed (h.one.pre.fit hC) h1.1) (disk_closed (h.two.pre.fit hB) h1.2))
    rcases h.splitX hw.1 with h1 | h1
    · obtain ⟨C, hC, h2, h3⟩ := h.one.inside h1 (fun h => hn (Or.inl h)) (h.runs1 h1 hna)
      refine ⟨C, ⟨Or.inl hC, h2⟩, fun B hB => ?_⟩
      rcases hB.1 with hB1 | hB1
      · exact h3 B hB1 hB.2
      · exact absurd ⟨h2.1, hB.2.1⟩ (hx C hC B hB1)
    · obtain ⟨C, hC, h2, h3⟩ := h.two.inside h1 (fun h => hn (Or.inr h)) (h.runs2 h1 hna)
      refine ⟨C, ⟨Or.inr hC, h2⟩, fun B hB => ?_⟩
      rcases hB.1 with hB1 | hB1
      · exact absurd ⟨hB.2.1, h2.1⟩ (hx B hB1 C hC)
      · exact h3 B hB1 hB.2
  fit := union_subset (fun _ hC => h.one.fit hC) fun _ hC => h.two.fit hC

theorem closed : Z.closed = Z₁.closed ∪ Z₂.closed := by
  rw [closed_eq h.pre, closed_eq h.one.pre, closed_eq h.two.pre, biUnion_union]
  have e : Z.rim = Z₁.rim ∪ Z₂.rim := by
    have e1 : ∀ s, (Z s).trace = (Z₁ s).trace ∪ (Z₂ s).trace := fun s =>
      Subset.antisymm (fun w hw => h.split hw) (union_subset h.one.tsub h.two.tsub)
    unfold BankPair.rim
    rw [e1, e1]; ext w; simp only [mem_union]; tauto
  rw [e]; ext w; simp only [mem_union]; tauto

/-- **The joined banks are ordered**, if both bands are bands in the half-plane. -/
theorem ordered (h1 : Z₁.ordered X₁) (h2 : Z₂.ordered X₂) (s1 : Z₁.closed ⊆ closure half) (s2 : Z₂.closed ⊆ closure half) :
    Z.ordered X ∧ Z.closed ⊆ closure half ∧ Z.disks = G₁ ∪ G₂ := by
  have hs : Z.closed ⊆ closure half := by rw [h.closed]; exact union_subset s1 s2
  refine ⟨ordered_of h.pre (N57_2Fin.band_closed Z) ⟨⟨_, fun h3 => N57_2Fin.south_out (hs h3)⟩, ?_⟩, hs, disks_eq h.pre⟩
  have c1 : IsConnected Z₁.closedᶜ := h1.2.2.2.2.2.2.2.2.2.2.2.1
  have c2 : IsConnected Z₂.closedᶜ := h2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi : Z₁.closed ∩ Z₂.closed = {X.run a} := Subset.antisymm h.meet (singleton_subset_iff.2 ⟨h.cl1 (h.mem1 .left), h.cl2 (h.mem2 .left)⟩)
  rw [h.closed]
  refine isPreconnected_of_forall_pair fun x hx y hy => ⟨connectedComponentIn (Z₁.closed ∪ Z₂.closed)ᶜ x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  refine N57_2Fin.jan_all (N57_2Fin.band_closed Z₁) (N57_2Fin.band_closed Z₂) (by rw [hi]; exact isPreconnected_singleton)
    (fun h3 => N57_2Fin.south_out (union_subset s1 s2 h3)) hx hy ?_ ?_
  · rw [c1.isPreconnected.connectedComponentIn fun h3 => hx (Or.inl h3)]; exact fun h3 => hy (Or.inl h3)
  · rw [c2.isPreconnected.connectedComponentIn fun h3 => hx (Or.inr h3)]; exact fun h3 => hy (Or.inr h3)

end Jn

end IGBlueprint.Lib.N50_2Fin
