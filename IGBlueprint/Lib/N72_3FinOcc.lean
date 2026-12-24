import IGBlueprint.Lib.N72_3FinLft

/-!
# Node 72.3: the joined band has the shape of the profile

`exists_two'`: the clock of the whole path, with the two parts. `walk_img`: a wall is the beginning of the joined side. `shapeJ`: `shape p (r, g)` for the joined band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen mem0 mem1 run_mem first_run prec_iff Whole)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest rim_of of_rim band_closed cov_zero cov_ne cov_cont cov_open cov_disc comp_of)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_8Fin (Bas once_of)
open IGBlueprint.Lib.N64_5Fin
open IGBlueprint.ConeCollision (raw)

local notation "I" => unitInterval

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ s v : ℝ} {V C : Chamber}
  {x y z w : Sph}

section
variable (h : Pair K e r r' t E W X R Y Z q V)
include h

theorem X_ne : X.start ≠ X.finish := by
  have := h.hW.1 .left
  rw [← this.2.2, ← this.2.1]
  exact fun e1 => zero_ne_one (this.1 mem0 mem1 e1.symm)

/-- The clock of the whole path, with the two parts. -/
theorem exists_two' : ∃ θ, Two (whole X Y E) X Y E θ ∧ (whole X Y E).part 0 θ = X ∧ (whole X Y E).part θ 1 = Y.map E := by
  obtain ⟨a1, a2⟩ := h.Y_ends
  have hj : X.finish = (Y.map E).start := h.old.finish.trans a1.symm
  have hV : (Y.map E).start ≠ (Y.map E).finish := by rw [a1, a2]; exact h.ne_zero 0
  obtain ⟨κ, hκ, j1, j2⟩ := N60_4Fin.join_split hj
  have h0 : 0 < κ := hκ.1.lt_of_ne fun e => h.X_ne (by rw [← j1, ← e, N60_4Fin.part_start, N60_4Fin.part_finish])
  have h1 : κ < 1 := hκ.2.lt_of_ne fun e => hV (by rw [← j2, e, N60_4Fin.part_start, N60_4Fin.part_finish])
  have hne : ∃ t ∈ I, (whole X Y E).run t ≠ (whole X Y E).run 0 := ⟨κ, hκ, fun e => h.X_ne (by
    rw [← j1, N60_4Fin.part_start, N60_4Fin.part_finish]; exact e.symm)⟩
  obtain ⟨τ, hτ⟩ := exists_rest hne mem0 hκ h0
  obtain ⟨τ', hτ'⟩ := exists_rest hne hκ mem1 h1
  have k1 : (whole X Y E).part 0 κ = X := j1
  have k2 : (whole X Y E).part κ 1 = Y.map E := j2
  rw [k1] at hτ; rw [k2] at hτ'
  obtain ⟨σ, hσ⟩ := exists_seen (h.Ec.mono h.root.sub) (h.old.inj.mono h.root.sub)
  exact ⟨κ, ⟨⟨h0, h1⟩, ⟨τ, hτ⟩, τ', σ, hτ', hσ⟩, k1, k2⟩

variable (hn : AtFoot E W q n)
include hn

/-- A wall is the beginning of the joined side. -/
theorem walk_img (s : Side) : ∃ b χ, b < 1 ∧ Trk E (Z s) 0 1 (join E Z W n s) 0 b χ := by
  obtain ⟨hJ, -, -⟩ := h.J_facts hn
  have hsub : E '' (Z s).trace ⊆ (join E Z W n s).trace := by rintro _ ⟨w, hw, rfl⟩; exact h.side_img hn hw
  obtain ⟨b, hb, eb⟩ := hsub ⟨_, run_mem (Z s) mem1, rfl⟩
  have hf : E (Z s).finish ≠ pt 0 := by
    cases s
    · rw [h.root.endL]; exact h.ne_zero _
    · rw [h.root.endR]; exact h.ne_zero _
  have hf' : E (Z s).finish ≠ pole := by
    intro e1
    have h1 := h.end_bank s
    rw [e1, ← h.W1 s] at h1
    have h2 : E (Z s).finish = (W s).run 1 := e1.trans (h.W1 s).symm
    cases s
    · rw [h.root.endL, ← h.W0 .left] at h2
      exact zero_ne_one ((h.hW.1 .left).1 mem0 mem1 h2)
    · rw [h.root.endR, ← hn.run] at h2
      exact hn.mem.2.ne ((h.hW.1 .right).1 (nI hn) mem1 h2)
  have b0 : 0 < b := hb.1.lt_of_ne fun e1 => hf (by rw [show (Z s).finish = (Z s).run 1 from rfl, ← eb, ← e1, (hJ s).2.1])
  have b1 : b < 1 := hb.2.lt_of_ne fun e1 => hf' (by rw [show (Z s).finish = (Z s).run 1 from rfl, ← eb, e1, (hJ s).2.2])
  obtain ⟨χ, T⟩ := Trk.of_sub (F := E) (h.root.walls s).2.1 (hJ s).1 mem0 mem1 zero_lt_one mem0 hb b0 (h.Ec.mono (h.wall_cl s)) (h.old.inj.mono (h.wall_cl s))
    hsub (by rw [show (Z s).run 0 = pole from (h.root.walls s).1, h.old.pole, (hJ s).2.1]) eb.symm
  exact ⟨b, χ, b1, T⟩

theorem riseJ (s : Side) : (join E Z W n s).interiorStart := by
  obtain ⟨b, χ, hb, T⟩ := h.walk_img hn s
  obtain ⟨a, ha, h1⟩ := h.root.rise s
  have haI : a ∈ I := ⟨ha.1.le, ha.2.le⟩
  have h2 := T.sub mem0 haI ha.1
  have h3 : 0 < χ a := by have := T.mono mem0 haI ha.1; rwa [T.left] at this
  have h4 : χ a < 1 := by
    have := T.mono haI mem1 ha.2; rw [T.right] at this; exact this.trans hb
  refine ⟨χ a, ⟨h3, h4⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := h2.surj (by rw [T.left]; exact ⟨hu.1.le, hu.2⟩)
  have hvI : v ∈ I := ⟨hv.1, hv.2.trans haI.2⟩
  have h5 : 0 < v := hv.1.lt_of_ne fun e1 => by rw [← e1, T.left] at hu; exact lt_irrefl _ hu.1
  rw [T.run v hvI]
  exact h.old.sub ⟨_, h1 ⟨v, ⟨h5, hv.2⟩, rfl⟩, rfl⟩

theorem nearJ (hK : K < 8) : ∀ t ∈ Ioo (0 : ℝ) 1, ((join E Z W n .left).run '' Ioo 0 t ∩ (join E Z W n).contacts).Nonempty := by
  intro t ht
  obtain ⟨b, χ, -, T⟩ := h.walk_img hn .left
  have hb : 0 < b := by have := T.mono mem0 mem1 zero_lt_one; rwa [T.left, T.right] at this
  have hu : min t b ∈ Icc 0 b := ⟨(lt_min ht.1 hb).le, min_le_right _ _⟩
  obtain ⟨v, hv, ev⟩ := T.surj hu
  have hv0 : 0 < v := hv.1.lt_of_ne fun e1 => by rw [← e1, T.left] at ev; exact (lt_min ht.1 hb).ne ev
  obtain ⟨_, ⟨w, hw, rfl⟩, hc⟩ := h.root.near hK (v / 2) ⟨by linarith, by linarith [hv.2]⟩
  have hwI : w ∈ I := ⟨hw.1.le, by linarith [hw.2, hv.2]⟩
  refine ⟨_, ⟨χ w, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · have := T.mono mem0 hwI hw.1; rwa [T.left] at this
  · have := T.mono hwI hv (by linarith [hw.2]); rw [ev] at this; exact this.trans_le (min_le_left _ _)
  · rw [T.run w hwI]; exact h.con_new hn hc

variable (hk : Two (whole X Y E) X Y E θ) (hA : AllGen r.W)
include hk hA

/-- The images of the disks are components. -/
theorem compJ (hC : C ∈ (join E Z W n).disks) :
    IsComp (disc \ coverDisk Complex.I '' (join E Z W n).rim) (coverDisk Complex.I '' C.U) := by
  have hU := N57_2Fin.disk_open hC
  have hUh := (h.enclosesJ hk hn).2.2.2 C hC
  have hcl : closure C.U ⊆ (join E Z W n).closed := fun _ hz => N47_2Fin.disk_closed hC hz
  have hcont : ContinuousOn (coverDisk Complex.I) (join E Z W n).closed := by
    rw [cov_dil, ← cone_eq]; exact N17_2Rev.continuous_dilation_neg_one.comp_continuousOn (h.F_cont hn)
  refine comp_of ((N57_2Fin.disk_conn hC).image _ (hcont.mono (subset_closure.trans hcl))) (cov_open _ hU hUh) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨cov_disc _ (hUh hx), ?_⟩
    rintro ⟨y, hy, e1⟩
    have hxo : x ∈ (join E Z W n).occupied := mem_iUnion₂.2 ⟨C, hC, hx⟩
    have h1 := h.F_inj hA hk hn hxo (Or.inr hy) (congrArg (dilation (-1)) e1.symm)
    exact h.occ_rim hk hn hxo (h1 ▸ hy)
  · have h1 : closure (coverDisk Complex.I '' C.U) ⊆ coverDisk Complex.I '' closure C.U :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed
    refine h1.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxU : x ∈ C.U
    · exact Or.inl ⟨x, hxU, rfl⟩
    · exact Or.inr ⟨x, N47_2Fin.front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩

theorem occupiedJ (p : ConeProfile) (hp : p.K = K) : occupied p (join E Z W n) (whole X Y E) := by
  have hcont : ContinuousOn (coverDisk Complex.I) (join E Z W n).closed := by
    rw [cov_dil, ← cone_eq]; exact N17_2Rev.continuous_dilation_neg_one.comp_continuousOn (h.F_cont hn)
  refine ⟨h.enclosesJ hk hn, hcont, fun x hx y hy e1 => h.F_inj hA hk hn hx (Or.inl hy) (congrArg (dilation (-1)) e1),
    fun C hC => h.compJ hn hk hA hC, fun z hz _ _ => ?_, h.riseJ hn, fun hK => h.nearJ hn (hp ▸ hK)⟩
  have hzA := h.J_sub hk hn .left hz.1
  ext s
  constructor
  · rintro ⟨hs, rfl⟩
    exact h.onceJ hk hn hs hz
  · rintro hs
    rw [mem_singleton_iff.1 hs]
    exact ⟨ft_mem _ _, first_run hzA⟩

end

section
variable (h : Pair K e r (r.rest t) t E W X R Y Z q V) (hn : AtFoot E W q n) (hk : Two (whole X Y E) X Y E θ)
  (hw : Whole r) (hA : AllGen r.W) (hr : r.resume t) (h0 : r.W 0 = 0)
include h hn hk hw hA hr h0

/-- **The joined band has the shape of the profile.** -/
theorem shapeJ (p : ConeProfile) (hp : p.K = K) (g : DiskField) : shape p (r, g) (join E Z W n) := by
  obtain ⟨e1, h1⟩ := h.liftA hk hn hw hA hr h0 p g
  show (p.lift (r, g)).liftsFrom _ _ ∧ (p.lift (r, g)).finish = pt 0 ∧ occupied p (join E Z W n) (p.lift (r, g))
  rw [e1]
  exact ⟨h1, h.whole_ends.2, h.occupiedJ hn hk hA p hp⟩

end

end Pair

end IGBlueprint.Lib.N72_3Fin
