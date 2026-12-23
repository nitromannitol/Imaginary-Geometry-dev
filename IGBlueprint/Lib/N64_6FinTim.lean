import IGBlueprint.Lib.N64_6FinPts
import IGBlueprint.Lib.N60_4FinLim

/-!
# Node 64.6: the first times of the whole path on the two sides

`Clk d θ`: the whole path is the old path up to its time `θ`, then the image of the intrinsic path. Along each joined side the first times of the whole path go
down (`joined_dn`), so the sides are run backwards.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen pre_of_ordered trace_closed walk_closed rim_trace run_mem mem0 mem1 first_run prec_iff)
open IGBlueprint.Lib.N60_4Fin (join_split part_start part_finish part_tr part_all ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest simple_move)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {g : Sph → ℝ} {c U V : Curve} {F : SphereMap}

/-! ### Values which go down along a curve -/

/-- `g` goes down along `c`. -/
def Dn (g : Sph → ℝ) (c : Curve) : Prop := StrictAntiOn (fun t => g (c.run t)) I

theorem Dn.part {a b : ℝ} {τ : ℝ → ℝ} {c' : Curve} (h : Rest c c' a b τ) (hc : StrictAntiOn (fun t => g (c.run t)) (Icc a b)) : Dn g c' := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := h.surj hx
  obtain ⟨v, hv, rfl⟩ := h.surj hy
  show g (c'.run _) < g (c'.run _)
  rw [h.run u hu, h.run v hv]
  exact hc hu hv ((h.lt_iff hu hv).1 hxy)

theorem Dn.whole {a b : ℝ} {τ : ℝ → ℝ} {c' : Curve} (h : Rest c c' a b τ) (hc : Dn g c') : StrictAntiOn (fun t => g (c.run t)) (Icc a b) := by
  intro u hu v hv huv
  have := hc (h.mem hu) (h.mem hv) ((h.lt_iff hu hv).2 huv)
  dsimp only at this
  rwa [h.run u hu, h.run v hv] at this

theorem Dn.map {σ : ℝ → ℝ} {c' : Curve} (h : Seen c c' F σ) (hc : Dn (g ∘ F) c) : Dn g c' := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := h.surj hx
  obtain ⟨v, hv, rfl⟩ := h.surj hy
  show g (c'.run _) < g (c'.run _)
  rw [h.run u hu, h.run v hv]
  exact hc hu hv ((h.mono.lt_iff_lt hu hv).1 hxy)

/-- The two parts of a simple join. -/
theorem join_rest (h : U.finish = V.start) (hU : U.start ≠ U.finish) (hV : V.start ≠ V.finish) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ τ τ', Rest (U.join V) U 0 κ τ ∧ Rest (U.join V) V κ 1 τ' := by
  obtain ⟨κ, hκ, j1, j2⟩ := join_split h
  have h0 : 0 < κ := hκ.1.lt_of_ne fun e => hU (by
    rw [← j1, ← e, part_start, part_finish])
  have h1 : κ < 1 := hκ.2.lt_of_ne fun e => hV (by
    rw [← j2, e, part_start, part_finish])
  have hne : ∃ t ∈ I, (U.join V).run t ≠ (U.join V).run 0 := ⟨κ, hκ, fun e => hU (by
    rw [← j1, part_start, part_finish, e])⟩
  obtain ⟨τ, hτ⟩ := exists_rest hne mem0 hκ h0
  obtain ⟨τ', hτ'⟩ := exists_rest hne hκ mem1 h1
  rw [j1] at hτ; rw [j2] at hτ'
  exact ⟨κ, ⟨h0, h1⟩, τ, τ', hτ, hτ'⟩

theorem Dn.join (h : U.finish = V.start) (hU : U.start ≠ U.finish) (hV : V.start ≠ V.finish) (h1 : Dn g U) (h2 : Dn g V) : Dn g (U.join V) := by
  obtain ⟨κ, hκ, τ, τ', r1, r2⟩ := join_rest h hU hV
  have := (h1.whole r1).union (h2.whole r2) (isGreatest_Icc hκ.1.le) (isLeast_Icc hκ.2.le)
  rw [Icc_union_Icc_eq_Icc hκ.1.le hκ.2.le] at this
  exact this

theorem Dn.simple (h : Dn g c) : c.Simple := fun _ hx _ hy e => h.injOn hx hy (congrArg g e)

/-- A curve along which the first times go down is run backwards. -/
theorem Dn.back {X : Curve} (h : Dn (ft X) c) (hs : c.trace ⊆ X.trace) : BackwardsOn X c := by
  refine ⟨hs, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [prec_iff h.simple ha hb]
  refine ⟨fun hab => ⟨hs (run_mem _ hb), hs (run_mem _ ha), h.antitoneOn ha hb hab⟩, fun h' => ?_⟩
  exact (h.le_iff_ge hb ha).1 h'.2.2

theorem dn_of_back {X : Curve} (hc : c.Simple) (h : BackwardsOn X c) : Dn (ft X) c := by
  intro a ha b hb hab
  have h1 := (h.2 _ (run_mem _ ha) _ (run_mem _ hb)).1 ((prec_iff hc ha hb).2 hab.le)
  exact h1.2.2.lt_of_ne fun e => hab.ne (hc ha hb (ft_inj h1.2.1 h1.1 e.symm))

/-! ### The clock of the whole path -/

/-- The whole path runs through the old path up to the time `θ`, then through the image of the intrinsic path. -/
def Clk (d : Fusion) (θ : ℝ) : Prop := θ ∈ Ioo (0 : ℝ) 1 ∧ ∃ τ τ', Rest (X d) (old d) 0 θ τ ∧ Rest (X d) ((Y d).map (inclusion d)) θ 1 τ'

section
variable (h : Base d)
include h

theorem Base.Y_cl : (Y d).trace ⊆ closure half := (trace_closed (pre_of_ordered h.inn.1)).trans h.inn.2.2.1

theorem Base.incl_zero : inclusion d (pt 0) = pt 0 := h.emb.1
theorem Base.incl_pole : inclusion d pole = rPlus d := h.emb.2.1

theorem Base.Y_ends : ((Y d).map (inclusion d)).start = rPlus d ∧ ((Y d).map (inclusion d)).finish = pt 0 := by
  have h1 := N7_4Fin.map_facts' (h.incl_cont.mono h.Y_cl)
  exact ⟨h1.1.trans ((congrArg _ h.start).trans h.incl_pole), h1.2.1.trans ((congrArg _ h.finish).trans h.incl_zero)⟩

theorem Base.plus_ne : rPlus d ≠ pt 0 := fun e => by
  have := h.incl_inj N17_2Chart.pole_mem N6_6.pt_zero_mem_closure_half (h.incl_pole.trans (e.trans h.incl_zero.symm))
  exact OnePoint.infty_ne_coe _ this

theorem Base.X_eq : X d = (old d).join ((Y d).map (inclusion d)) := h.glue.2.2.2.2.2.2.1

theorem exists_clk : ∃ θ, Clk d θ := by
  obtain ⟨a1, a2⟩ := h.Y_ends
  have h1 : (old d).start ≠ (old d).finish := by
    have := h.oldShape.2.1.1.1 .left
    rw [← this.2.2, ← this.2.1]
    exact fun e => zero_ne_one (this.1 mem0 mem1 e.symm)
  obtain ⟨κ, hκ, τ, τ', r1, r2⟩ := join_rest (U := old d) (V := (Y d).map (inclusion d)) a1.symm h1 (by rw [a1, a2]; exact h.plus_ne)
  rw [← h.X_eq] at r1 r2
  exact ⟨κ, hκ, τ, τ', r1, r2⟩

end

section
variable (hk : Clk d θ)
include hk

theorem Clk.old_sub : (old d).trace ⊆ (X d).trace := by
  obtain ⟨-, τ, τ', r1, -⟩ := hk; exact r1.trace_sub

theorem Clk.new_sub : ((Y d).map (inclusion d)).trace ⊆ (X d).trace := by
  obtain ⟨-, τ, τ', -, r1⟩ := hk; exact r1.trace_sub

theorem Clk.ft_old {z : Sph} (hz : z ∈ (old d).trace) : ft (X d) z ∈ Icc 0 θ := by
  obtain ⟨-, τ, τ', r1, -⟩ := hk
  rw [r1.trace] at hz
  obtain ⟨t, ht, he⟩ := hz
  have h2 : ft (X d) z ≤ t := N4_1.firstTime_le (r1.sub ht) he
  exact ⟨(ft_mem _ _).1, h2.trans ht.2⟩

theorem Clk.ft_new {z : Sph} (hz : z ∈ (X d).trace) (h : z ∉ (old d).trace) : θ < ft (X d) z := by
  obtain ⟨-, τ, τ', r1, -⟩ := hk
  by_contra hn
  exact h (r1.mem_trace hz ⟨(ft_mem _ _).1, not_lt.1 hn⟩)

theorem Clk.lt_old {x y : Sph} (hx : x ∈ (old d).trace) (hy : y ∈ (old d).trace) : ft (X d) x < ft (X d) y ↔ ft (old d) x < ft (old d) y := by
  have h1 := hk.ft_old hx; have h2 := hk.ft_old hy
  have hxX := hk.old_sub hx; have hyX := hk.old_sub hy
  obtain ⟨-, τ, τ', r1, -⟩ := hk
  rw [show ft (old d) x = _ from r1.first hxX h1, show ft (old d) y = _ from r1.first hyX h2, r1.lt_iff h1 h2]

theorem Clk.piece_old {C : Chamber} (h1 : C.enter ∈ (old d).trace) (h2 : C.leave ∈ (old d).trace) (hle : ft (X d) C.enter ≤ ft (X d) C.leave) :
    C.piece (X d) = C.piece (old d) := by
  have h3 := hk.ft_old h1; have h4 := hk.ft_old h2
  have hxX := hk.old_sub h1; have hyX := hk.old_sub h2
  obtain ⟨-, τ, τ', r1, -⟩ := hk
  exact (r1.between hxX h3 hyX h4 hle).symm

variable (h : Base d)
include h

omit hk in
theorem Base.seen : ∃ σ, Seen (Y d) ((Y d).map (inclusion d)) (inclusion d) σ :=
  exists_seen (h.incl_cont.mono h.Y_cl) (h.incl_inj.mono h.Y_cl)

theorem Clk.mem_new {x : Sph} (hx : x ∈ (Y d).trace) : inclusion d x ∈ (X d).trace := by
  obtain ⟨σ, hσ⟩ := h.seen
  exact hk.new_sub (hσ.trace ▸ mem_image_of_mem _ hx)

theorem Clk.lt_new {x y : Sph} (hx : x ∈ (Y d).trace) (hy : y ∈ (Y d).trace) (hx' : inclusion d x ∉ (old d).trace)
    (hy' : inclusion d y ∉ (old d).trace) : ft (X d) (inclusion d x) < ft (X d) (inclusion d y) ↔ ft (Y d) x < ft (Y d) y := by
  have a1 := hk.mem_new h hx; have a2 := hk.mem_new h hy
  have b1 := hk.ft_new a1 hx'; have b2 := hk.ft_new a2 hy'
  obtain ⟨σ, hσ⟩ := h.seen
  obtain ⟨-, τ, τ', -, r1⟩ := hk
  have e1 : ft (X d) (inclusion d x) ∈ Icc θ 1 := ⟨b1.le, (ft_mem _ _).2⟩
  have e2 : ft (X d) (inclusion d y) ∈ Icc θ 1 := ⟨b2.le, (ft_mem _ _).2⟩
  rw [← r1.lt_iff e1 e2, ← r1.first a1 e1, ← r1.first a2 e2, hσ.first hx, hσ.first hy, hσ.mono.lt_iff_lt (ft_mem _ _) (ft_mem _ _)]

theorem Clk.piece_new {B : Chamber} (hp : (Y d).precedes B.enter B.leave) (hx' : inclusion d B.enter ∉ (old d).trace)
    (hy' : inclusion d B.leave ∉ (old d).trace) (hle : ft (X d) (inclusion d B.enter) ≤ ft (X d) (inclusion d B.leave)) :
    (B.image (inclusion d)).piece (X d) = (B.piece (Y d)).map (inclusion d) := by
  have a1 := hk.mem_new h hp.1; have a2 := hk.mem_new h hp.2.1
  have b1 := hk.ft_new a1 hx'; have b2 := hk.ft_new a2 hy'
  obtain ⟨σ, hσ⟩ := h.seen
  obtain ⟨-, τ, τ', -, r1⟩ := hk
  exact (r1.between a1 ⟨b1.le, (ft_mem _ _).2⟩ a2 ⟨b2.le, (ft_mem _ _).2⟩ hle).symm.trans (hσ.between hp)

/-- The first times go down on the old sides. -/
theorem Clk.old_dn (s : Side) : Dn (ft (X d)) (oldBanks d s) := by
  have h1 := dn_of_back (h.oldWalk s).1 (h.oldShape.2.1.1.2.2.2.2.2.2.1 s)
  intro a ha b hb hab
  exact (hk.lt_old (h.old_sub s (run_mem _ hb)) (h.old_sub s (run_mem _ ha))).2 (h1 ha hb hab)

/-- They go down on an upper arm which meets the old path only in its last point. -/
theorem Clk.arm_dn (s : Side) {b : ℝ} (hb : b ∈ I) (hoff : ∀ t ∈ Icc 0 b, inclusion d ((intrinsic d s).run t) ∈ (old d).trace → t = b) :
    StrictAntiOn (fun t => ft (X d) (inclusion d ((intrinsic d s).run t))) (Icc 0 b) := by
  have hbk := h.inn.1.2.2.2.2.2.2.1 s
  have h1 := dn_of_back (h.walk s).1 hbk
  have hI : ∀ {t}, t ∈ Icc 0 b → t ∈ I := fun ht => ⟨ht.1, ht.2.trans hb.2⟩
  intro t ht t' ht' htt
  have n1 : inclusion d ((intrinsic d s).run t) ∉ (old d).trace := fun e => (htt.trans_le ht'.2).ne (hoff t ht e)
  have y1 := hbk.1 (run_mem _ (hI ht)); have y2 := hbk.1 (run_mem _ (hI ht'))
  by_cases n2 : inclusion d ((intrinsic d s).run t') ∈ (old d).trace
  · exact (hk.ft_old n2).2.trans_lt (hk.ft_new (hk.mem_new h y1) n1)
  · exact (hk.lt_new h y2 y1 n2 n1).2 (h1 (hI ht) (hI ht') htt)

end

end IGBlueprint.Lib.N64_6Fin
