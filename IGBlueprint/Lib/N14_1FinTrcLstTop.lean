import IGBlueprint.Lib.N14_1FinTrcLstMat

/-!
# `LastS`: the same last region

`φ` is the chart for `d`, `χ` the one for `d'`, and `χ ∘ a` is the chart for `d'` with `d'.f ∘ (χ ∘ a) = d.f ∘ φ` (`Pr`). `Pr.agree`: matching free points of
the banks of `d` and `d'` have the same preimage. So the word pushed for `d` serves for `d'` also.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLst
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn half_cases real_closed real_not pole_not)
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N6_4Fin (rl)
open IGBlueprint.Lib.N77_3Fin.Sup (rl_of real_rl)

local notation "I" => unitInterval

/-- The situation: both charts and the change of charts. -/
structure Pr (N : ℕ) (B : ℝ) (d d' : ChordData) (q q' : Side → Pok) (u v : ℂ → ℝ) (φ χ : SphereMap) (g g' : ℝ → ℝ) (a b : SphereMap) : Prop where
  h : Poks N B d q u v
  h' : Poks N B d' q' u v
  m : Match d d' q q'
  F : Far q φ g
  F' : Far q' χ g'
  ca : Cht a
  cb : Cht b
  eq : ∀ z ∈ closure half, d'.f (χ (a z)) = d.f (φ z)
  ba : ∀ z ∈ closure half, b (a z) = z
  ab : ∀ z ∈ closure half, a (b z) = z

variable {N : ℕ} {B : ℝ} {d d' : ChordData} {q q' : Side → Pok} {u v : ℂ → ℝ} {φ χ a b : SphereMap} {g g' : ℝ → ℝ}

namespace Pr

variable (P : Pr N B d d' q q' u v φ χ g g' a b)
include P

theorem cht : Cht (χ ∘ a) := P.F'.cht.comp P.ca

theorem zero : χ (a (pt 0)) = pt 0 :=
  P.h'.tip _ (P.cht.maps N17_2Chart.pt_zero_mem) ((P.eq _ N17_2Chart.pt_zero_mem).trans (by rw [P.F.zero, P.m.tip]))

theorem top : χ (a pole) = pole :=
  (P.h'.ends _ (P.cht.maps pole_closed)).1 ((P.eq _ pole_closed).trans (by rw [P.F.top]; exact (P.h.ends _ pole_closed).2 rfl))

/-- Boundary points of the two regions are the same. -/
theorem out {z : Sph} (hz : z ∈ closure half) (h1 : φ z ∉ half) : χ (a z) ∉ half := fun h2 => by
  have h3 : d.f (φ z) ∈ d'.region := P.eq z hz ▸ ⟨_, h2, rfl⟩
  have hz' : z ∉ half := fun h => h1 (P.F.cht.up h)
  have hs := fun j => (P.h.ok j).sct'
  rcases P.F.bdy hs hz hz' with ⟨j, _, h4⟩ | ⟨_, h4 | h4 | ⟨j, h4⟩ | ⟨j, y, hy, h4⟩⟩
  · exact h1 h4
  · rw [h4, (P.h.ends _ pole_closed).2 rfl] at h3
    exact pole_not (P.h'.good.2.2 h3)
  · rw [h4, P.m.tip] at h3
    exact not_reg P.h'.good N17_2Chart.pt_zero_mem (by rw [← real_zero]; exact real_not 0) h3
  · obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h4
    rw [← e] at h1
    rw [← e, P.m.far j t ht] at h3
    have hr : ∃ y : ℝ, (q' j).κ' t = y := by
      rcases far_real hs ht h1 with rfl | rfl
      · exact ⟨_, (P.h'.ok j).sct'.zero⟩
      · exact ⟨_, (P.h'.ok j).sct'.one⟩
    obtain ⟨y, hy⟩ := hr
    rw [hy] at h3
    exact not_reg P.h'.good (real_closed y) (real_not y) h3
  · obtain ⟨y', _, _, h5, _⟩ := P.m.bank j y hy
    rw [h4, ← h5] at h3
    exact not_reg P.h'.good (real_closed y') (real_not y') h3

/-- Inner points of the far cuts correspond to each other. -/
theorem onfar {z : Sph} (hz : z ∈ closure half) {j : Side} (h1 : φ z ∈ (q j).far ∩ half) : χ (a z) ∈ (q' j).far := by
  obtain ⟨⟨_, ⟨t, ht, rfl⟩, e⟩, h2⟩ := h1
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
    · rw [← h, (P.h.ok j).sct'.zero] at e; rw [← e] at h2; exact real_not _ h2
    · rw [h, (P.h.ok j).sct'.one] at e; rw [← e] at h2; exact real_not _ h2
  have h3 : pt ((q' j).κ' t) ∈ half := ⟨_, (P.h'.ok j).sct'.up t ht', rfl⟩
  have h4 : d'.f (χ (a z)) = d'.f (pt ((q' j).κ' t)) := by rw [P.eq z hz, ← e, P.m.far j t ht]
  have h5 : χ (a z) ∈ half := by
    by_contra hn
    exact not_reg P.h'.good (P.cht.maps hz) hn (by show d'.f (χ (a z)) ∈ _; rw [h4]; exact ⟨_, h3, rfl⟩)
  rw [P.h'.good.2.1.1.2.2.1.injOn h5 h3 h4]
  exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- Off the two source intervals the second chart is real. -/
theorem real {x : ℝ} (hx : ∀ j, x ∉ Ioo (g (min (q j).b' (q j).c')) (g (max (q j).b' (q j).c'))) : ∃ r, (χ ∘ a) (realPt x) = realPt r := by
  obtain ⟨y, _, e⟩ := P.F.real x hx
  rcases half_cases (P.cht.maps (real_closed x)) with h | h | h
  · exact absurd h (P.out (real_closed x) (by rw [e]; exact real_not y))
  · exact absurd (P.cht.inj (real_closed x) pole_closed (h.trans P.top.symm)) (real_pole x)
  · exact h

theorem off {j : Side} {y : ℝ} (hy : (q j).free j y) (i : Side) : g y ∉ Ioo (g (min (q i).b' (q i).c')) (g (max (q i).b' (q i).c')) := fun hn => by
  have h1 := (P.F.cut i _ hn).2
  rw [P.F.eq y (free_out (fun j => (P.h.ok j).sct') hy)] at h1
  exact real_not y h1

/-- **The second chart is increasing.** -/
theorem inc {x y : ℝ} (hx : ∀ j, x ∉ Ioo (g (min (q j).b' (q j).c')) (g (max (q j).b' (q j).c')))
    (hy : ∀ j, y ∉ Ioo (g (min (q j).b' (q j).c')) (g (max (q j).b' (q j).c'))) (hxy : x < y) : rl (χ ∘ a) x < rl (χ ∘ a) y := by
  refine inc3 P.cht P.top (l₁ := g (min (q .left).b' (q .left).c')) (l₂ := g (max (q .left).b' (q .left).c')) (r₁ := g (min (q .right).b' (q .right).c'))
    (r₂ := g (max (q .right).b' (q .right).c')) ?_ ?_ (fun x h1 h2 => P.real fun j => by cases j <;> assumption) (hx .left) (hx .right) (hy .left) (hy .right) hxy
  · have h1 := sct_left (P.h.ok .left).sct'
    exact P.F.org ▸ P.F.mono (max_le (h1.1.trans h1.2).le h1.2.le)
  · have h1 := sct_right (P.h.ok .right).sct'
    exact P.F.org ▸ P.F.mono (le_min (h1.1.trans h1.2).le h1.1.le)

theorem org (j : Side) : (0 : ℝ) ∉ Ioo (g (min (q j).b' (q j).c')) (g (max (q j).b' (q j).c')) := fun hn => by
  have h1 := (P.F.cut j _ hn).2
  rw [real_zero, P.F.zero, ← real_zero] at h1
  exact real_not 0 h1

theorem ray {j : Side} {y : ℝ} (hy : (q j).free j y) {r : ℝ} (e : (χ ∘ a) (realPt (g y)) = realPt r) : r ∈ j.ray := by
  have h0 : rl (χ ∘ a) 0 = 0 := rl_of (by rw [real_zero]; exact P.zero)
  have h1 := P.F.ray (fun j => (P.h.ok j).sct') hy.1
  have h2 : rl (χ ∘ a) (g y) = r := rl_of e
  cases j
  · have h3 : 0 < (-1 : ℝ) * g y := h1
    have h4 := P.inc (P.off hy) P.org (show g y < 0 by linarith)
    show 0 < (-1 : ℝ) * r; linarith
  · have h3 : 0 < (1 : ℝ) * g y := h1
    have h4 := P.inc P.org (P.off hy) (show 0 < g y by linarith)
    show 0 < (1 : ℝ) * r; linarith

/-- The preimage of a free point is not at an end of a far cut. -/
theorem not_end {j i : Side} {y r : ℝ} (hy : (q j).free j y) (e : (χ ∘ a) (realPt (g y)) = realPt r)
    (hr : r = min (q' i).b' (q' i).c' ∨ r = max (q' i).b' (q' i).c') : False := by
  have hs := fun j => (P.h.ok j).sct'
  have hs' := fun j => (P.h'.ok j).sct'
  have hlt : min (q' i).b' (q' i).c' < max (q' i).b' (q' i).c' := by
    refine min_lt_max.2 fun h => ?_
    have h1 := (hs' i).lt; rw [h] at h1; exact lt_irrefl _ h1
  have hro : ∀ k, r ∉ Ioo (min (q' k).b' (q' k).c') (max (q' k).b' (q' k).c') := fun k hn => by
    exact P.F'.miss k r hn ⟨_, P.ca.maps (real_closed _), e⟩
  have h1 : a (realPt (g y)) = realPt (g' r) :=
    P.F'.cht.inj (P.ca.maps (real_closed _)) (real_closed _) (e.trans (P.F'.eq r hro).symm)
  have hb : b (realPt (g' r)) = realPt (g y) := by rw [← h1]; exact P.ba _ (real_closed _)
  -- the interval of the cut ends there
  have hgl : g' (min (q' i).b' (q' i).c') < g' (max (q' i).b' (q' i).c') := by
    refine lt_of_le_of_ne (P.F'.mono hlt.le) fun h => hlt.ne (P.F'.ne (fun k hn => ?_) h)
    have h2 := (in_pocket (hs' k)).1 hn
    have h3 : max (q' i).b' (q' i).c' ∈ i.ray := by rcases max_choice (q' i).b' (q' i).c' with h | h <;> rw [h] <;> [exact (hs' i).out; exact (hs' i).inn]
    obtain rfl := ray_ne h3 h2.1
    exact lt_irrefl _ hn.2
  have hcl : g' r ∈ closure (Ioo (g' (min (q' i).b' (q' i).c')) (g' (max (q' i).b' (q' i).c'))) := by
    rw [closure_Ioo hgl.ne]
    rcases hr with rfl | rfl
    · exact left_mem_Icc.2 hgl.le
    · exact right_mem_Icc.2 hgl.le
  -- near it the first chart avoids the far cuts
  have hφc : Continuous fun x : ℝ => φ (b (realPt x)) :=
    (P.F.cht.cont.comp P.cb.cont P.cb.maps).comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_closed
  have hfc : ∀ k, IsClosed (q k).far := fun k =>
    ((isCompact_Icc.image_of_continuousOn (hs k).cont).image OnePoint.continuous_coe).isClosed
  have hO : ∀ᶠ x in 𝓝 (g' r), φ (b (realPt x)) ∉ (q .left).far ∧ φ (b (realPt x)) ∉ (q .right).far := by
    have h2 : φ (b (realPt (g' r))) = realPt y := by rw [hb]; exact P.F.eq y (free_out hs hy)
    exact (hφc.continuousAt.eventually ((hfc .left).isOpen_compl.mem_nhds (by show φ (b (realPt (g' r))) ∈ _; rw [h2]; exact free_far hs hy .left))).and
      (hφc.continuousAt.eventually ((hfc .right).isOpen_compl.mem_nhds (by show φ (b (realPt (g' r))) ∈ _; rw [h2]; exact free_far hs hy .right)))
  obtain ⟨x, hx, hx'⟩ := (mem_closure_iff_frequently.1 hcl |>.and_eventually hO).exists
  have hz := P.cb.maps (real_closed x)
  have h3 : χ (a (b (realPt x))) ∈ half := by rw [P.ab _ (real_closed x)]; exact (P.F'.cut i x hx).2
  have h4 : b (realPt x) ∉ half := fun h => real_not x (P.ab _ (real_closed x) ▸ P.ca.up h)
  rcases P.F.bdy hs hz h4 with ⟨k, h5, _⟩ | ⟨h5, _⟩
  · cases k
    · exact hx'.1 h5
    · exact hx'.2 h5
  · exact P.out hz h5 h3

/-- **Matching free points have the same preimage.** -/
theorem agree {j : Side} {y y' : ℝ} (hy : (q j).free j y) (hy' : (q' j).free j y') (e : d'.f (realPt y') = d.f (realPt y)) :
    (χ ∘ a) (realPt (g y)) = realPt y' := by
  obtain ⟨r, hr⟩ := P.real (P.off hy)
  have h1 := P.ray hy hr
  have h2 : (q' j).free j r := by
    by_contra hn
    have h3 : |(q' j).c'| ≤ |r| ∧ |r| ≤ |(q' j).b'| := by
      by_contra h4
      rw [not_and_or, not_le, not_le] at h4
      exact hn ⟨h1, h4⟩
    have hs := (P.h'.ok j).sct'
    have hin : ∀ {t : ℝ}, r = t → t = (q' j).b' ∨ t = (q' j).c' → False := fun {t} h4 h5 => by
      refine P.not_end (i := j) hy hr ?_
      rw [h4]
      rcases h5 with rfl | rfl
      · rcases le_total (q' j).b' (q' j).c' with h | h
        · exact .inl (min_eq_left h).symm
        · exact .inr (max_eq_left h).symm
      · rcases le_total (q' j).b' (q' j).c' with h | h
        · exact .inr (max_eq_right h).symm
        · exact .inl (min_eq_right h).symm
    rcases h3.1.eq_or_lt with h4 | h4
    · exact hin (abs_inj (le_of_lt h1) (le_of_lt hs.inn) h4.symm) (.inr rfl)
    rcases h3.2.eq_or_lt with h5 | h5
    · exact hin (abs_inj (le_of_lt h1) (le_of_lt hs.out) h5) (.inl rfl)
    · exact P.F'.miss j r ((in_pocket hs).2 ⟨h1, h4, h5⟩) ⟨_, P.ca.maps (real_closed _), hr⟩
  rw [hr]
  refine congrArg realPt (P.m.inj' j h2 hy' ?_)
  show d'.f (realPt r) = d'.f (realPt y')
  rw [e, ← hr]
  refine (P.eq _ (real_closed _)).trans ?_
  rw [P.F.eq y (free_out (fun j => (P.h.ok j).sct') hy)]

/-- The order of matching free points is the same. -/
theorem ord {j : Side} {y s y' s' : ℝ} (hy : (q j).free j y) (hs : (q j).free j s) (ey : (χ ∘ a) (realPt (g y)) = realPt y')
    (es : (χ ∘ a) (realPt (g s)) = realPt s') (hlt : |y| ≤ |s|) : |y'| ≤ |s'| := by
  have h1 := P.ray hy ey
  have h2 := P.ray hs es
  have key : ∀ {y s y' s' : ℝ}, (q j).free j y → (q j).free j s → (χ ∘ a) (realPt (g y)) = realPt y' → (χ ∘ a) (realPt (g s)) = realPt s' → y ≤ s → y' ≤ s' := by
    intro y s y' s' hy hs ey es h
    rcases (P.F.mono h).eq_or_lt with h3 | h3
    · rw [h3] at ey; exact (real_inj (ey.symm.trans es)).le
    · have h4 := P.inc (P.off hy) (P.off hs) h3
      rw [rl_of ey, rl_of es] at h4; exact h4.le
  have h3 := hy.1
  have h4 := hs.1
  cases j
  · have k1 : 0 < (-1 : ℝ) * y := h3
    have k2 : 0 < (-1 : ℝ) * s := h4
    have k3 : 0 < (-1 : ℝ) * y' := h1
    have k4 : 0 < (-1 : ℝ) * s' := h2
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hlt ⊢
    linarith [key hs hy es ey (by linarith)]
  · have k1 : 0 < (1 : ℝ) * y := h3
    have k2 : 0 < (1 : ℝ) * s := h4
    have k3 : 0 < (1 : ℝ) * y' := h1
    have k4 : 0 < (1 : ℝ) * s' := h2
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hlt ⊢
    exact key hy hs ey es hlt

/-- **The data which remain of `d` remain of `d'` too.** -/
theorem rmd : Rmd d' q' u N B ⟨push g d.w, d.f ∘ φ⟩ (χ ∘ a) where
  legal := (P.F.rmd P.h).legal
  bdd := (P.F.rmd P.h).bdd
  cht := P.cht
  zero := P.zero
  top := P.top
  eq p hp := (P.eq p hp).symm
  off j := (P.F'.off j).mono_left (by rintro _ ⟨z, hz, rfl⟩; exact ⟨a z, P.ca.up hz, rfl⟩)
  bd y hy := by
    have h1 : a (realPt y) ∉ half := fun h => real_not y (P.ba _ (real_closed y) ▸ P.cb.up h)
    rcases P.F'.bdy (fun j => (P.h'.ok j).sct') (P.ca.maps (real_closed y)) h1 with ⟨j, h2, _⟩ | ⟨h2, _⟩
    · exact ⟨j, h2⟩
    · exact absurd hy h2
  read j y' hy' := by
    obtain ⟨y, hy, -, e, ec⟩ := P.m.bank' j y' hy'
    exact ⟨g y, P.F.ray (fun j => (P.h.ok j).sct') hy.1, P.agree hy hy' e.symm, (P.F.cum P.h hy).trans ec⟩
  mark j n hn := by
    rcases P.F.marks P.h j n hn with h1 | ⟨y, hy, e, h1, -, h2⟩
    · exact .inl (P.onfar (real_closed _) h1)
    right
    have fb : (q j).free j (q j).b := ⟨(P.h.ok j).sct.out, .inr (P.h.ok j).out⟩
    have fb' : (q' j).free j (q' j).b := ⟨(P.h'.ok j).sct.out, .inr (P.h'.ok j).out⟩
    have fy : (q j).free j y := ⟨hy, .inr ((P.h.ok j).out.trans_le h1)⟩
    obtain ⟨y', hy', -, e', -⟩ := P.m.bank j y fy
    have a1 := P.agree fy hy' e'
    have a2 := P.agree fb fb' (P.m.near j).symm
    have h3 := P.ord fb fy a2 a1 h1
    refine ⟨y', hy'.1, h3, by rw [e]; exact a1, fun r hr hle => ?_⟩
    have fr : (q' j).free j r := ⟨hr, .inr (((P.h'.ok j).out.trans_le h3).trans_le hle)⟩
    obtain ⟨s, hs, -, es, -⟩ := P.m.bank' j r fr
    have a3 := P.agree hs fr es.symm
    rw [← es]
    refine h2 s hs.1 ?_
    by_contra hn
    have h4 := P.ord hs fy a3 a1 (not_le.1 hn).le
    have h5 : r = y' := abs_inj (le_of_lt hr) (le_of_lt hy'.1) (h4.antisymm hle)
    rw [h5] at a3
    have h6 := real_inj (P.cht.inj (real_closed _) (real_closed _) (a3.trans a1.symm))
    exact hn (P.F.ne (free_out (fun j => (P.h.ok j).sct') fy) h6 ▸ le_rfl)

end Pr

/-- **Piece 2 of the chain of cuts: the same last region.** -/
theorem lastS : LastS := by
  intro N B E d d' q q' u v _ _ h h' m hw
  obtain ⟨φ, g, F⟩ := far_exists h
  obtain ⟨χ, g', F'⟩ := far_exists h'
  obtain ⟨a, b, ca, cb, e, ba, ab⟩ := pair F F' h h' m
  exact ⟨_, φ, χ ∘ a, F.rmd h, Pr.rmd ⟨h, h', m, F, F', ca, cb, e, ba, ab⟩, F.way h hw⟩

end IGBlueprint.Lib.N14_1FinTrcLst
