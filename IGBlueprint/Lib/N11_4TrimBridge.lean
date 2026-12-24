import IGBlueprint.Lib.N11_4TrimChoiceFar
import IGBlueprint.Lib.N11_3FinGeo

/-! # Node 11.4: the room of the near junction gives a bridge

The paths of `LabelRoom` supply every field of `Bridge` but two. The crossing of the past goes from the `v` side of
its box to the `w` side, so it meets the middle line `re = 1`. A flank which uses a label crosses the box of the label
after its last visit to the gate, so its point on the middle line lies beyond the cut. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

/-- A connected part of the strip of a box which joins the `v` side to the `w` side meets the middle line. -/
theorem meets_middle {B : EndBox} (hB : B.valid) {S : Set Sph} (hS : IsPreconnected S)
    (sub : S ⊆ B.F '' {z ∈ EndBox.strip | z.re ∈ Icc (0 : ℝ) 2}) (hv : (S ∩ B.v).Nonempty)
    (hw : (S ∩ B.w).Nonempty) : ∃ z : ℂ, z.re = 1 ∧ |z.im| < 1 ∧ B.F z ∈ S := by
  obtain ⟨hc, hi, -⟩ := hB
  have closedPart : ∀ T : Set ℂ, IsClosed T → IsClosed (B.F '' (EndBox.frame ∩ T)) := fun T hT => by
    have fc : IsCompact EndBox.frame := by
      have e : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4 : ℝ) 4 := by
        ext z
        simp [EndBox.frame, Complex.mem_reProdIm, abs_le]
      rw [e]
      exact isCompact_Icc.reProdIm isCompact_Icc
    exact ((fc.inter_right hT).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  have c1 := closedPart _ (isClosed_le Complex.continuous_re continuous_const : IsClosed {z : ℂ | z.re ≤ 1})
  have c2 := closedPart _ (isClosed_le continuous_const Complex.continuous_re : IsClosed {z : ℂ | 1 ≤ z.re})
  have cover : S ⊆ B.F '' (EndBox.frame ∩ {z : ℂ | z.re ≤ 1}) ∪ B.F '' (EndBox.frame ∩ {z : ℂ | 1 ≤ z.re}) := by
    intro p hp
    obtain ⟨z, ⟨zs, -⟩, rfl⟩ := sub hp
    rcases le_total z.re 1 with k | k
    · exact Or.inl ⟨z, ⟨zs.1, k⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨zs.1, k⟩, rfl⟩
  have m1 : (S ∩ B.F '' (EndBox.frame ∩ {z : ℂ | z.re ≤ 1})).Nonempty := by
    obtain ⟨p, hp, z, ⟨zf, zr⟩, rfl⟩ := hv
    exact ⟨_, hp, z, ⟨zf, by rw [mem_setOf_eq, zr]; exact zero_le_one⟩, rfl⟩
  have m2 : (S ∩ B.F '' (EndBox.frame ∩ {z : ℂ | 1 ≤ z.re})).Nonempty := by
    obtain ⟨p, hp, z, ⟨zf, zr⟩, rfl⟩ := hw
    exact ⟨_, hp, z, ⟨zf, by rw [mem_setOf_eq, zr]; exact one_le_two⟩, rfl⟩
  obtain ⟨p, hp, ⟨z, ⟨zf, zl⟩, e1⟩, ⟨z', ⟨zf', zr⟩, e2⟩⟩ :=
    isPreconnected_closed_iff.1 hS _ _ c1 c2 cover m1 m2
  have zz : z = z' := hi zf zf' (e1.trans e2.symm)
  obtain ⟨y, ⟨ys, -⟩, ey⟩ := sub hp
  have zy : z = y := hi zf ys.1 (e1.trans ey.symm)
  refine ⟨z, le_antisymm zl (zz ▸ zr), zy ▸ ys.2, ?_⟩
  rw [e1]
  exact hp

/-- A connected part of a simple curve which holds its start and misses `run τ` lies before `τ`. -/
theorem before_point {b : Curve} (hb : b.Simple) {τ : ℝ} (hτ : τ ∈ unitInterval) {S : Set Sph}
    (hS : IsPreconnected S) (sub : S ⊆ b.trace) (start : b.start ∈ S) (miss : b.run τ ∉ S) :
    S ⊆ b.run '' Icc 0 τ := by
  have cl : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → IsClosed (b.run '' Icc u v) := fun u v hu hv =>
    (isCompact_Icc.image_of_continuousOn
      ((N1_2.continuousOn_run b).mono (Icc_subset_Icc hu hv))).isClosed
  have cover : S ⊆ b.run '' Icc 0 τ ∪ b.run '' Icc τ 1 := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := sub hp
    rcases le_total u τ with k | k
    · exact Or.inl ⟨u, ⟨hu.1, k⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨k, hu.2⟩, rfl⟩
  intro p hp
  rcases cover hp with k | k
  · exact k
  exfalso
  have m1 : (S ∩ b.run '' Icc 0 τ).Nonempty := ⟨_, start, 0, ⟨le_rfl, hτ.1⟩, rfl⟩
  obtain ⟨q, hq, ⟨u, hu, e1⟩, ⟨v, hv, e2⟩⟩ :=
    isPreconnected_closed_iff.1 hS _ _ (cl 0 τ le_rfl hτ.2) (cl τ 1 hτ.1 le_rfl) cover m1 ⟨p, hp, k⟩
  have uv : u = v := hb ⟨hu.1, hu.2.trans hτ.2⟩ ⟨hτ.1.trans hv.1, hv.2⟩ (e1.trans e2.symm)
  have ut : u = τ := le_antisymm hu.2 (uv ▸ hv.1)
  exact miss (ut ▸ e1.symm ▸ hq)

/-- **A flank which uses a label has a point of the middle line of its box beyond the cut.** -/
theorem tie_beyond {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {D H : ℝ} {c : Curve} (hc : c.Simple) (hh : halfChord c) (hok : J.flankOK (J.flank κ t) t D H c) :
    ∃ z : ℂ, z.re = 1 ∧ |z.im| < 1 ∧ dilation (Real.exp (J.e.sign * (D + P.off))) (P.X.B.F z) ∈
      closure (c.trace \ (c.cutTo J.e (cutOf J κ t D)).trace) := by
  obtain ⟨τ, τ01, -, fin, far, onv, -⟩ := label_beyond hJ hP hc hh hok
  obtain ⟨-, hB, -, -⟩ := flank_facts hJ hP
  rw [hP] at hok
  obtain ⟨⟨-, zs, pass, -, -⟩, -⟩ := hok
  obtain ⟨bs, bt, b0⟩ := back_facts (e := J.e) hc hh
  set d := D + P.off with hd
  set a' := J.e.outward (zoomEnd J.e d c) with ha'
  obtain ⟨-, across, -, away⟩ := pass
  obtain ⟨T, v1, C, -, -⟩ := N11_3Fin.exists_cut hB a'
  set g := dilation (Real.exp (-(J.e.sign * d))) with hg
  set g' := dilation (Real.exp (J.e.sign * d)) with hg'
  have inv : ∀ w, g' (g w) = w := undil _
  have gc : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gc' : Continuous g' := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have e : a' = (J.e.outward c).map g := outward_zoom J.e d c
  have a's : a'.Simple := outward_simple zs J.e
  have a't : a'.trace = g '' c.trace := by rw [e, N30_2Trace.trace_map _ gc, outward_trace]
  have T1 : T ≤ 1 := C.T_mem.2
  have v0 : 0 ≤ v1 := C.σ_mem.1
  have vT : v1 ≤ T := C.σ_mem.2
  have tr : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → (N11_3Fin.seg a'.run u v).trace = a'.run '' Icc u v :=
    fun u v hu huv hv => N15_1.trace_part a' hu huv hv
  have ct : (P.X.B.crossing a').trace = a'.run '' Icc v1 T := by rw [C.cross, tr v1 T v0 vT T1]
  have ft : (P.X.B.fromW a').trace = a'.run '' Icc T 1 := by rw [C.fromW, tr T 1 C.T_mem.1 T1 le_rfl]
  obtain ⟨-, cs, cf, csub, -⟩ := across
  have conn : IsPreconnected (P.X.B.crossing a').trace := by
    rw [ct]
    exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run a').mono (Icc_subset_Icc v0 T1))
  have ends : (P.X.B.crossing a').start ∈ (P.X.B.crossing a').trace ∧
      (P.X.B.crossing a').finish ∈ (P.X.B.crossing a').trace :=
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  obtain ⟨z, zr, zi, on⟩ := meets_middle hB conn csub ⟨_, ends.1, cs⟩ ⟨_, ends.2, cf⟩
  refine ⟨z, zr, zi, ?_⟩
  have notv : P.X.B.F z ∉ P.X.B.v := by
    rintro ⟨y, ⟨yf, yr⟩, ey⟩
    have zf : z ∈ EndBox.frame :=
      ⟨⟨by rw [zr]; norm_num, by rw [zr]; norm_num⟩, zi.le.trans (by norm_num)⟩
    have : y = z := hB.2.1 yf zf ey
    rw [this, zr] at yr
    exact one_ne_zero yr
  rw [ct] at on
  obtain ⟨u, hu, eu⟩ := on
  have vv : a'.run v1 ∈ P.X.B.v := by
    have h := cs
    have st : (P.X.B.crossing a').start = a'.run v1 := by
      rw [C.cross]
      exact Lib.N1_1J.part_start _ v1 T
    rwa [st] at h
  have vu : v1 < u := lt_of_le_of_ne hu.1 fun k => notv (by rw [← eu, ← k]; exact vv)
  have u01 : u ∈ unitInterval := ⟨v0.trans hu.1, hu.2.trans T1⟩
  have off : ∀ s ∈ Icc u 1, a'.run s ∉ P.X.B.v := fun s hs => by
    have s01 : s ∈ unitInterval := ⟨u01.1.trans hs.1, hs.2⟩
    rcases le_or_gt s T with k | k
    · exact C.v_off s s01 (vu.trans_le hs.1) k
    · intro m
      exact disjoint_left.1 away (by rw [ft]; exact ⟨s, ⟨k.le, hs.2⟩, rfl⟩) m
  set S := g' '' (a'.run '' Icc u 1) with hS
  have Sc : IsPreconnected S :=
    (isPreconnected_Icc.image _ ((N1_2.continuousOn_run a').mono (Icc_subset_Icc u01.1 le_rfl))).image _
      gc'.continuousOn
  have Ssub : S ⊆ (J.e.outward c).rev.trace := by
    rw [bt]
    rintro _ ⟨p, ⟨s, hs, rfl⟩, rfl⟩
    have : a'.run s ∈ g '' c.trace := a't ▸ ⟨s, ⟨u01.1.trans hs.1, hs.2⟩, rfl⟩
    obtain ⟨q, hq, eq⟩ := this
    rw [← eq, inv]
    exact hq
  have Sst : (J.e.outward c).rev.start ∈ S := by
    refine ⟨a'.finish, ⟨1, ⟨u01.2, le_rfl⟩, rfl⟩, ?_⟩
    have f1 : a'.finish = g (J.e.outward c).finish := by
      rw [e]
      exact N62_6Fin.finish_map' gc.continuousOn
    rw [f1, inv, b0]
    exact (outward_ends J.e hh).2
  have miss : (J.e.outward c).rev.run τ ∉ S := by
    rintro ⟨p, ⟨s, hs, rfl⟩, ep⟩
    rw [← fin] at ep
    obtain ⟨q, hq, eq⟩ := onv
    have : a'.run s = q := by
      have := congrArg g (ep.trans eq.symm)
      have inv' : ∀ w, g (g' w) = w := fun w => by
        have h := undil (-(J.e.sign * d)) w
        rwa [neg_neg] at h
      rwa [inv', inv'] at this
    refine off s hs (this ▸ ?_)
    obtain ⟨y, ⟨yf, yr, -⟩, ey⟩ := hq
    exact ⟨y, ⟨yf, yr⟩, ey⟩
  have key := before_point bs τ01 Sc Ssub Sst miss
  rw [far]
  exact key ⟨_, ⟨u, ⟨le_rfl, u01.2⟩, rfl⟩, by rw [eu]⟩

/-- **Every chord with the two half flanks has a bridge.** -/
theorem bridgeExists (κ : Shape) : Every κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Nonempty (Bridge J₀ κ x) := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ x ok hs
  obtain ⟨-, ⟨τ, sign, room⟩, -⟩ := st.room₀
  choose γ t₀ time cont inside _start face block goal level offMid using room
  have face' : ∀ s : Side, ∃ η : ℂ, η ∈ roomStart ∧ η.im = τ * s.sign * 2 ∧
      γ s (t₀ s) = dilation (Real.exp (J₀.e.sign * (J₀.box κ).off)) ((J₀.box κ).X.B.F η) := by
    intro s
    obtain ⟨_, ⟨η, ⟨h1, h2⟩, rfl⟩, h3⟩ := face s
    exact ⟨η, h1, h2, h3.symm⟩
  choose η ηs ηi meet using face'
  have crossing : ∃ ξ ∈ roomStart, (J₀.box κ).X.B.F ξ ∈ (x.cross J₀ κ).trace := by
    obtain ⟨-, -, eB, -, -, bv, -⟩ := N11_4F.box_facts st.ends.ok₀ st.allows₀
    obtain ⟨-, -, mem, -⟩ := ok.front
    obtain ⟨-, cs, cf, csub⟩ := bv.2.2.2.2.2.2.2.1 _ mem
    have conn : IsPreconnected ((J₀.box κ).F.box.crossing (x.past J₀ κ)).trace :=
      isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
    obtain ⟨z, zr, zi, on⟩ := meets_middle bv.1 conn csub
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, cs⟩ ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, cf⟩
    refine ⟨z, ⟨by rw [zr]; norm_num, by rw [zr]; norm_num, zi.le.trans (by norm_num)⟩, ?_⟩
    rw [← eB]
    exact on
  obtain ⟨ξ, ξs, on⟩ := crossing
  have tie : ∀ s : Side, ∃ ζ ξ' : ℂ, ∀ P, J₀.flank κ s = some P → ζ ∈ roomStart ∧ ξ' ∈ roomStart ∧
      γ s 1 = dilation (Real.exp (J₀.e.sign * P.off)) (P.X.B.F ζ) ∧
      dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) (P.X.B.F ξ') ∈ beyond J₀ κ x s := by
    intro s
    cases hP : J₀.flank κ s with
    | none => exact ⟨0, 0, fun P h => (Option.some_ne_none P h.symm).elim⟩
    | some P =>
      have g := goal s
      unfold Junction.roomGoal at g
      rw [hP] at g
      obtain ⟨_, ⟨ζ, ⟨ζs, -⟩, rfl⟩, eζ⟩ := g
      obtain ⟨z, zr, zi, on'⟩ := tie_beyond st.ends.ok₀ hP (hs s).2 (hs s).1 (ok.flanks₀ s)
      refine ⟨ζ, z, fun P' h => ?_⟩
      cases h
      exact ⟨ζs, ⟨by rw [zr]; norm_num, by rw [zr]; norm_num, zi.le.trans (by norm_num)⟩, eζ.symm, on'⟩
  choose ζ ξ' tie using tie
  exact ⟨⟨τ, γ, t₀, ξ, η, sign, time, cont, inside, ξs, on, fun s => ⟨ηs s, ηi s⟩, meet, block, goal, level,
    offMid, ζ, ξ', tie⟩⟩

end Choice

end IGBlueprint.Lib.N11_4
