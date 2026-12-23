import IGBlueprint.Lib.N11_4WlkRbaJoin
import IGBlueprint.Lib.N11_4RbaSep
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4: `BaseStep`

`flanks_meet`: the shore of the alternative domain on one side and the flank of the chord on the other side have only the end
in common, in the window. `baseStep`: the fixed cut and hull, and the domain of every key.

Copy of `N11_4RbaRoot` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rba

open IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S O R : Set Sph} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- A side of the flanks: the flank where there is a shield, the ray where there is none. -/
def Edge (J : Junction) (x : DepChord) (t : Side) (p : Sph) : Prop :=
  if J.e.wallValue (J.p.wall t) = 0 then p ∈ closure t.physicalRay else p ∈ flk J x t

/-- Two points of one side are joined off the region. -/
theorem edge_jnd (hJ : Fit J) {Z : Set Sph} (sP : Seat J P Z) (B : Base J P r₀ K₁ U₀ S O R)
    (hPb : Disjoint P (J.box .free).F.box.area) (ok : Chd J x r N₀ B₀) (Fl : Flanks J P Z x) {t : Side} {p q : Sph}
    (hp : Edge J x t p) (hq : Edge J x t q) (mp : Mid p) (mq : Mid q) :
    Jnd (x.zoomed J .redraw).region (value p) (value q) := by
  have F := Fl.facts
  unfold Edge at hp hq
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · rw [ite_eq_left h] at hp hq
    exact jnd_ray ok.good.2.2 hp hq mp mq
  · rw [ite_eq_right h] at hp hq
    obtain ⟨G, s, hG⟩ := exists_cut2 hJ sP B Fl h
    rw [← hG.im] at hp hq
    refine jnd_path hG.cont hG.inj hG.start hG.fin (fun u hu => ?_) hp hq mp mq
    have h1 : G u ∈ flk J x t := hG.im ▸ mem_image_of_mem _ hu
    exact ⟨(F.arc t h).2.1 h1, fun h2 => disjoint_left.1 (region_off ok) h2 (Or.inr (mem_iUnion.2 ⟨⟨t, h⟩, h1⟩))⟩

/-- A boundary value close to the end, on each side of the chord. -/
theorem exists_bank (ok : Chd J x r N₀ B₀) (F : FlankFacts J P x) (s : Side) {V : Set Sph}
    (hV : V ∈ 𝓝 (J.e.turn (pt 0))) : ∃ y ∈ s.ray, (x.zoomed J .redraw).f (realPt y) ∈ V ∧
      Mid ((x.zoomed J .redraw).f (realPt y)) ∧ Edge J x (departSide J.e s) ((x.zoomed J .redraw).f (realPt y)) := by
  have hf := ok.good.2.1
  set f := (x.zoomed J .redraw).f with hfd
  have e0 : realPt 0 = pt 0 := by simp [realPt]
  have hcr : Continuous fun y : ℝ => realPt y := OnePoint.continuous_coe.comp continuous_ofReal
  have hc : Continuous fun y : ℝ => f (realPt y) := hf.2.comp_continuous hcr N2_9.realPt_mem_closure_half
  have hl : f (realPt 0) = J.e.turn (pt 0) := by rw [e0]; exact ok.launch
  have hW : V ∩ J.e.near (-(20 * J.L)) ∈ 𝓝 (f (realPt 0)) := by
    rw [hl]
    exact inter_mem hV ((N10_9Fin.isOpen_near _ _).mem_nhds (N11_4Rfl.end_near _ _))
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hW)
  have hs : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hs2 : s.sign * s.sign = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨y, hy, hne⟩ := fibre_no_interval hf ok.good.2.2 (J.e.turn (pt 0)) (x₀ := s.sign * (ε / 2)) (half_pos hε)
  have hyr : 0 < s.sign * y := by
    rcases hs with h | h <;> rw [h] at hy ⊢ <;> [linarith [hy.1]; linarith [hy.2]]
  have hyb : |y| < ε := by
    rcases hs with h | h <;> rw [h] at hy <;> rw [abs_lt] <;> constructor <;> linarith [hy.1, hy.2]
  obtain ⟨h1, h2⟩ := hεV (show y ∈ ball (0 : ℝ) ε by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
  have hgo : f (realPt y) ≠ J.e.turn pole := fun h => goal_out J.e (20 * J.L) (h ▸ h2)
  have hfl : f (realPt y) ∈ flk J x (departSide J.e s) := flank_banks ok s y hyr
  refine ⟨y, hyr, h1, mid_of hne hgo, ?_⟩
  unfold Edge
  split_ifs with h
  · exact (F.wall _ h).1 ⟨hfl, h2⟩
  · exact hfl

theorem depart_opp (e : End) (s : Side) : departSide e s.opp = (departSide e s).opp := by
  unfold departSide; split_ifs <;> rfl

theorem depart_surj (e : End) (t : Side) : ∃ s, departSide e s = t := by
  unfold departSide
  split_ifs
  · exact ⟨t, rfl⟩
  · exact ⟨t.opp, by cases t <;> rfl⟩

/-- **The two sides meet only at the ends.** -/
theorem edges_apart (hJ : Fit J) {Z : Set Sph} (sP : Seat J P Z) (B : Base J P r₀ K₁ U₀ S O R)
    (hPb : Disjoint P (J.box .free).F.box.area) (ok : Chd J x r N₀ B₀) (Fl : Flanks J P Z x) {t : Side} {p : Sph}
    (hp : Edge J x t p) (hq : Edge J x t.opp p) (mp : Mid p) : False := by
  have F := Fl.facts
  obtain ⟨s, rfl⟩ := depart_surj J.e t
  rw [← depart_opp] at hq
  have hf := ok.good.2.1
  obtain ⟨y, hy, -, my, ey⟩ := exists_bank ok F s univ_mem
  have hne : J.e.turn (pt 0) ≠ (x.zoomed J .redraw).f (realPt y) := fun h => by
    rcases ends_line J.e with ⟨k, -⟩ | ⟨k, -⟩
    exacts [my.1 (h ▸ k), my.2 (h ▸ k)]
  obtain ⟨z, hz, hzV, mz, ez⟩ := exists_bank ok F s.opp (isOpen_compl_singleton.mem_nhds hne)
  have h1 := edge_jnd hJ sP B hPb ok Fl ey hp my mp
  have h2 := edge_jnd hJ sP B hPb ok Fl hq ez mp mz
  have h := h1.trans h2
  have hyz : (x.zoomed J .redraw).f (realPt z) ≠ (x.zoomed J .redraw).f (realPt y) := hzV
  cases s
  · have a1 : y < 0 := by have : 0 < Side.left.sign * y := hy; simp [Side.sign] at this; exact this
    have a2 : 0 < z := by have : 0 < Side.right.sign * z := hz; simp [Side.sign] at this; exact this
    exact sides_apart hf ok.good.2.2 ok.launch ok.goal a1 a2 my mz hyz.symm h
  · have a1 : 0 < y := by have : 0 < Side.right.sign * y := hy; simp [Side.sign] at this; exact this
    have a2 : z < 0 := by have : 0 < Side.left.sign * z := hz; simp [Side.sign] at this; exact this
    exact sides_apart hf ok.good.2.2 ok.launch ok.goal a2 a1 mz my hyz h.symm

theorem keyFits (hJ : Fit J) {Z : Set Sph} (sP : Seat J P Z) (B : Base J P r₀ K₁ U₀ S O R)
    (hPb : Disjoint P (J.box .free).F.box.area) (ok : Chd J x r N₀ B₀) (Fl : Flanks J P Z x) : KeyFits J K₁ x := by
  have F := Fl.facts
  have hL := hJ.pos
  constructor
  · intro p hp hpK
    rw [rcut_eq hJ B.dom F] at hp
    rcases hp with (hp | hp) | hp
    · exact halfCompl_subset_depCut J .redraw x hp
    · exact absurd hp hpK
    · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, rfl⟩ := (F.sub i.1 i.2).1 hp
      exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨i.1, hq⟩))
  · intro t p _ hw hs hq
    by_contra hne
    have mp : Mid p := mid_of hne fun h => goal_out J.e (12 * J.L) (h ▸ hw)
    refine edges_apart hJ sP B hPb ok Fl (t := t) ?_ ?_ mp
    · unfold Edge
      unfold shoreOf at hs
      split_ifs at hs ⊢ with h
      · exact hs
      · exact (F.sub t h).1 hs
    · unfold Edge
      split_ifs with h
      · exact (F.wall _ h).1 ⟨hq, near_sub _ (by linarith) hw⟩
      · exact hq

theorem redrawDomain (hJ : Fit J) {Z : Set Sph} (sP : Seat J P Z) (B : Base J P r₀ K₁ U₀ S O R)
    (hPh : halfᶜ ⊆ P) (hPb : Disjoint P (J.box .free).F.box.area) (ok : Chd J x r N₀ B₀) (Fl : Flanks J P Z x) :
    ∃ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U := by
  have F := Fl.facts
  have hL := hJ.pos
  have D := B.dom
  obtain ⟨C, c1, c2, c3, c4, c5, c6⟩ := exists_join hJ sP B hPh hPb ok Fl
  have hne : ctr J ≠ J.e.turn (pt 0) := fun h => N11_4FrC.turn_ne J.e (h ▸ area_half hJ (ctr_area J))
  have hc : ctr J ∈ C \ {J.e.turn (pt 0)} := ⟨c4, hne⟩
  have hcr := c6 hc
  have hUs : connectedComponentIn (rcut J K₁ (x.key J))ᶜ (ctr J) ⊆ (rcut J K₁ (x.key J))ᶜ := connectedComponentIn_subset _ _
  have hci : ctr J ∈ (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} :=
    ⟨⟨1, 0⟩, ⟨⟨show (-1 : ℝ) < 1 by norm_num, show (1 : ℝ) < r₀ by linarith [D.range.1]⟩,
      show |(0 : ℝ)| < 8 / 5 by norm_num⟩, rfl⟩
  have hfr : {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, D.range.2]⟩, by linarith [hz.2]⟩
  have hbox : (J.box .free).F.box.valid := (hJ.box).valid.1
  have hsub : connectedComponentIn (rcut J K₁ (x.key J))ᶜ (ctr J) ⊆ U₀ := by
    have h0 := D.inner hci
    obtain ⟨z, hz, e⟩ := D.comp
    rw [e] at h0 ⊢
    rw [connectedComponentIn_eq h0]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left)
  refine ⟨connectedComponentIn (rcut J K₁ (x.key J))ᶜ (ctr J), {
    comp := ⟨_, hcr, rfl⟩
    sub := hsub
    inner := ?_
    conn := rcut_conn hJ D F
    loc := rcut_loc hJ D F
    punct := fun p hp hpK => rcut_punct hJ D F (closure_mono (fun q hq => not_not.1 fun h => hUs hq (Or.inl (Or.inl h))) hp) hpK
    join := ⟨C, c1, c2, c3, c4, c5.subset_connectedComponentIn hc c6⟩ }⟩
  refine IsPreconnected.subset_connectedComponentIn ?_ hci fun p hp h => ?_
  · exact (N11_4FrD.convex_obox _ _ _).isPreconnected.image _ (hbox.1.mono hfr)
  · have hpa : p ∈ (J.box .free).F.box.area := image_mono hfr hp
    have hpU := region_sub D (D.inner hp)
    rw [rcut_eq hJ D F] at h
    rcases h with h | h
    · exact hpU h
    · obtain ⟨i, h⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hPb (F.inP i.1 ⟨(F.sub i.1 i.2).1 h, area_near hJ (by linarith) hpa⟩) hpa

/-- **W2.** -/
theorem baseStepG : BaseStepG := by
  intro J hJ hd P Z γ sP hγ
  obtain ⟨r₀, K₁, U₀, S, O, R, B, hPK⟩ := exists_base hJ hd sP.closed sP.area hγ
  exact ⟨r₀, K₁, U₀, S, B.dom, B.win, hPK, fun r N₀ B₀ x ok F =>
    ⟨keyFits hJ sP B sP.area ok F, redrawDomain hJ sP B sP.low sP.area ok F⟩⟩

end IGBlueprint.Lib.N11_4Wlk.Rba
