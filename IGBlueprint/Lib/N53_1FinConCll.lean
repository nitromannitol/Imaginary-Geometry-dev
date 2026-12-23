import IGBlueprint.Lib.N53_1FinConHot
import IGBlueprint.Lib.N53_1FinConCel
import IGBlueprint.Lib.N53_1FinLat
import IGBlueprint.Lib.N53_1FinW

/-!
# Node 53.1: the arms of each label in the band bound its past in its cell

`gd_shf`, `occ_shf'`: the walls and the lenses in another section. `cellTwo_of`: `CellTwo` from the statement on the host in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N29_12Fin (Lab Fits rs)
open IGBlueprint.Lib.N36_2Fin (dl project_dl liftMap_dl scaled_dl)
open IGBlueprint.Lib.N40_4Fin (walls LineP Two sector_shift)
open IGBlueprint.Lib.N42_4Fin (ae_gd ae_fib ae_walls r_pos prob_wp)
open IGBlueprint.Lib.N48_4Fin (Shf Str dl_neg dl_neg' deck_neg deck_neg')

variable {K : ℝ} {G : HGraph} {p : Seed} {d d' : Walls} {l : Lens} {m : ℤ} {v : ℂ}

theorem lineP_shf {a a' : Passage} (h : LineP a) (hs : Shf m a a') : LineP a' :=
  ⟨hs.line h.line, hs.I.trans h.I, by rw [hs.arg, h.arg, hs.pos, N29_1.logSecants_deck]⟩

theorem two_shf {a c a' c' : Passage} (h : Two a.pos c.pos) (h1 : Shf m a a') (h2 : Shf m c c') : Two a'.pos c'.pos := by
  refine ⟨h1.line h.lo, h2.line h.up, ?_, ?_, ?_⟩
  · rw [h1.pos, h2.pos]; exact N29_9Fin.below_shift h.lo h.up h.le m
  · have := N29_9Fin.below_shift h.up (N29_2.properLine_deck h.lo 1) h.next m
    rw [h1.pos, h2.pos]
    convert this using 1
    funext t; simp only [Function.comp, IGBlueprint.deck]; push_cast; ring
  · have h3 : (a'.gapRegion c').Nonempty := by rw [h1.gap h2 h.lo h.up]; exact Set.Nonempty.image _ h.gap
    exact h3

/-- The walls of two sections. -/
structure Sh (p : Seed) (d d' : Walls) (m : ℤ) : Prop where
  low : Shf m (wallLines p d).1 (wallLines p d').1
  upp : Shf m (wallLines p d).2 (wallLines p d').2

theorem Sh.symm (h : Sh p d d' m) : Sh p d' d (-m) := ⟨h.low.symm, h.upp.symm⟩

theorem gd_shf (h : N42_4Fin.Gd p d) (H : Sh p d d' m) : N42_4Fin.Gd p d' := ⟨two_shf h.two H.low H.upp, lineP_shf h.low H.low, lineP_shf h.upp H.upp⟩

/-- **The walls in all sections of the field.** -/
theorem sh_ae (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, (∀ m : ℤ, Sh p (sectorWalls p (shift x.rep (n * p.r))) (sectorWalls p (shift (shift x.rep (n * p.r)) (m * p.r))) m) ∧
    sectorShape K p (sectorWalls p (shift x.rep (n * p.r))) := by
  filter_upwards [N48_6Fin.realStep K p hK hp] with x a n
  obtain ⟨b1, b2⟩ := a.shf n
  refine ⟨fun m => ?_, N48_4Fin.shape_shf a.shape b1 b2⟩
  obtain ⟨c1, c2⟩ := a.shf (n + m)
  have e : shift (shift x.rep (n * p.r)) (m * p.r) = shift x.rep (((n + m : ℤ) : ℝ) * p.r) := by
    rw [N21_2.shift_shift_window]; push_cast; ring_nf
  rw [e]
  have key : ∀ {a a' a'' : Passage}, Shf n a a' → Shf (n + m) a a'' → Shf m a' a'' := fun {a a' a''} h h' =>
    ⟨by rw [h'.pos, h.pos]; funext t; simp only [Function.comp, IGBlueprint.deck]; push_cast; ring, h'.I.trans h.I.symm, h'.arg.trans h.arg.symm⟩
  exact ⟨key b1 c1, key b2 c2⟩

theorem runs_of_tl {x f : ℝ → ℂ} {t : ℝ} {σ : ℝ → ℝ} (h : Tl x f t σ) : Runs x f t := ⟨σ, h.cont, h.mono, h.eq⟩

/-- **The arms of each label in the band bound its past in its cell**, given the walls. -/
theorem cellTwo_of (hH : HostStepT) : CellTwo := by
  intro K G p v I hp hv J hJ
  have hK := I.narrow
  have hg := hp.2.2.1
  have hr := r_pos hp
  have hq : p.q = dual K := hp.2.1
  have hk : flowing p.q := N29_12Fin.flowing_of hg (N40_2Rep.sector_q_lt hp)
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 N29_12Fin.frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hk
  obtain ⟨S, hS, hRg, hRd⟩ := N62_8Fin.rigidStep (hq ▸ hk : flowing (dual K))
  set T : Set ℂ := insert v (range rs ∪ N31_2Fin.dy) with hT
  have hTc : T.Countable := ((countable_range rs).union N31_2Fin.countable_dy).insert v
  -- the facts of the whole plane
  have h1 := two_of_full hp (A := fun g => ∀ j : ℤ, Ful p hk hG F v (deck j v.log) S T g) (ful_ae hK hp hG hF hv (hq ▸ hS) hTc)
  have h2 := two_of_full hp (A := fun g => ∀ j : ℤ, deck j v.log ∈ sectorInterior p (sectorWalls p g) → Land p g (deck j v.log)) (landStep K p v hK hp hv)
  have h3 := two_of_full hp (A := fun g => (∀ m : ℤ, Sh p (sectorWalls p g) (sectorWalls p (shift g (m * p.r))) m) ∧ sectorShape K p (sectorWalls p g)) (sh_ae hK hp)
  have h4 : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, sectorWalls p y = d := ae_fib hp hJ (q := fun d y => sectorWalls p y = d) (ae_of_all _ fun x => rfl)
  -- the law in the cells
  obtain ⟨J', hJ', hR⟩ := N40_4Fin.fieldStep K p hp
  have := prob_wp hp
  have h5 : ∀ᵐ d ∂(wpField p.r).map (walls p), J d = J' d := ae_walls hp (N27_1Fin.given_unique hJ hJ' (N24_2Fin.stdAe_std _))
  obtain ⟨ℓ, -, hℓ⟩ := N42_4Fin.exists_vals hp
  filter_upwards [h1 J hJ, h2 J hJ, h3 J hJ, h4, h5, hR, ae_gd hp, hℓ] with d a1 a2 a3 a4 a5 a6 a7 a8
  have a9 := hot_all hH I hp hS hRg hRd a7 a8 (μ := J d) (fun l hl => by rw [a5]; exact a6.2 l hl) v
  filter_upwards [a1, a2, a3, a4, a9] with y b1 b2 b3 b4 b5 n j g u hu l hl hs hul
  have b3' := (b3 0).1 n
  rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero, b4] at b3'
  have hd : N42_4Fin.Gd p (sectorWalls p g) := gd_shf a7 b3'
  have hok := hd.lift hl
  -- the same cell in the section of the lower wall
  have hl₀ : (dl l (-n)).occupied p d := N48_4Fin.occ_shf (b3 n).2 b3'.symm.low b3'.symm.upp hl
  have hs₀ : (dl l (-n)).scaled := scaled_dl.2 hs
  set x := bk l u with hx
  have hxH : x ∈ H := (dom_iff hok (dom_cl hok hul)).2 hul
  have hxu : l.liftMap x = u := (bk_mem (dom_cl hok hul)).2
  have hue : Complex.exp u = v := by show Complex.exp (deck j v.log) = v; rw [exp_deck', Complex.exp_log hv]
  have hot := b5 _ hl₀ hs₀ x hxH (by rw [project_dl]; show Complex.exp (l.liftMap x) = v; rw [hxu, hue])
  have hfld : ufd p (dl l (-n)) y = ufd p l g := by
    have e := N48_6Fin.field_dl hl₀.1.1 (a7.lift hl₀) (N40_4Fin.project_conf hl₀.1 a7.inj).2.1 p n y
    rw [dl_neg'] at e
    unfold ufd; rw [← e]
  -- the sample
  have B := b1 n j
  have L := b2 n j hu
  have M : Smp p (sectorWalls p g) l hk hG F v u S g (armOf p g u) := by
    refine ⟨hd, hl, B.wal, B.arm, B.cont, B.zero, fun L hL => ?_, hul, fun e => ?_⟩
    · obtain ⟨g', ⟨h1, -⟩, h2⟩ := B.disk L hL; exact ⟨g', h1, h2⟩
    · obtain ⟨⟨t, t0, σ, h1⟩, t', t0', σ', h2⟩ := L
      cases e
      exacts [⟨t', t0', runs_of_tl h2⟩, ⟨t, t0, runs_of_tl h1⟩]
  have X : Smx p hk hG F v u T g (armOf p g u) := by
    refine ⟨fun L hL => ?_, B.beg, hue, fun z hz => .inr (.inr hz), fun i => .inr (.inl ⟨i, rfl⟩), .inl rfl⟩
    obtain ⟨g', ⟨h1, h1'⟩, h2⟩ := B.disk L hL
    exact ⟨g', fun e => (h1.gp e e).fst, h1', h2⟩
  have C := hot.cod n
  rw [dl_neg', hfld] at C
  have R : Rdc K p l g (armOf p g u) (lst x) hW x := M.rdc hq X C rfl
  exact M.arms hq hRg hRd R rfl (fun e => hfld ▸ hot.pers e) (fun e => lateGo hK hRg) (lst_ix hxH) (hfld ▸ hot.good) (cel_ufd hq G g)

end IGBlueprint.Lib.N53_1Fin
