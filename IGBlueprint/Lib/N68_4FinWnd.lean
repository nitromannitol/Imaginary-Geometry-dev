import IGBlueprint.S68OrderData
import IGBlueprint.Lib.N60_3FinJoi
import IGBlueprint.Lib.N68_4FinReg

/-!
# Node 68.4: the second clause

`intervals_of`: if the path `value ∘ f ∘ A.run` is continuous and has no two separate intervals which wind around each other, then `noCrossingIntervals A f`. The loop
of the text is written as one function on `[0, 1]` with four pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open IGBlueprint.Lib.N60_3Fin (cat join_fun)

/-- A change of the clock. -/
theorem inc_clk {γ : ℝ → ℂ} {φ : ℝ → ℝ} (h : Clk φ) (hγ : Nz γ 0 1) : inc (fun t => γ (φ t)) 0 1 = inc γ 0 1 := by
  obtain ⟨L, hL⟩ := hγ.log zero_le_one
  rw [inc_eq hL zero_le_one, inc_eq (L := fun t => L (φ t)) ⟨hL.1.comp h.cont h.maps, fun t ht => hL.2 _ (h.maps ht)⟩ zero_le_one, h.one, h.zero]

theorem argOf_log {z ℓ : ℂ} (h : Complex.exp ℓ = z) : ArgOf ℓ.im z := by
  subst h
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- The winding of a loop given by a function. -/
theorem winds_of_fun {G : ℝ → ℂ} (hG : Nz G 0 1) (he : G 0 = G 1) (h0 : inc G 0 1 = 0) : (Curve.ofFun fun t => pt (G t)).winds 0 0 := by
  have hF : ContinuousOn (fun t => pt (G t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hG.1
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  set c := Curve.ofFun fun t => pt (G t) with hc
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, c.run t = pt (G u) := fun t ht => by
    obtain ⟨u, hu, e⟩ := hφ.surj ht
    exact ⟨u, hu, by rw [← e]; exact hφ.run u hu⟩
  have hn : Nz (fun t => value (c.run t)) 0 1 := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨u, hu, e⟩ := hval t ht
      have h1 : ContinuousAt value (c.run t) := WindSwap.continuousAt_value (by rw [e]; exact OnePoint.coe_ne_infty _)
      exact h1.comp_continuousWithinAt ((N59_2Fin.continuous_run c).continuousWithinAt)
    · obtain ⟨u, hu, e⟩ := hval t ht
      show value (c.run t) ≠ 0
      rw [e]; exact hG.2 u hu
  obtain ⟨L, hL⟩ := hn.log zero_le_one
  have hi : L 1 - L 0 = 0 := by
    rw [← inc_eq hL zero_le_one, ← inc_clk hφ.toClk hn, ← h0]
    refine inc_congr zero_le_one ⟨hn.1.comp hφ.cont hφ.maps, fun t ht => hn.2 _ (hφ.maps ht)⟩ fun t ht => ?_
    show value (c.run (φ t)) = G t
    rw [hφ.run t ht]; rfl
  refine ⟨?_, ?_, fun t => (L t).im, Complex.continuous_im.comp_continuousOn hL.1, fun t ht => ?_, ?_⟩
  · show c.run 0 = c.run 1
    have e0 := hφ.run 0 ⟨le_rfl, zero_le_one⟩
    have e1 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hφ.zero] at e0; rw [hφ.one] at e1
    rw [e0, e1, he]
  · rintro ⟨t, ht, e⟩
    obtain ⟨u, -, e'⟩ := hval t ht
    rw [e'] at e; exact OnePoint.coe_ne_infty _ e
  · rw [sub_zero]; exact argOf_log (hL.2 t ht)
  · show (L 1).im - (L 0).im = _
    rw [← Complex.sub_im, hi]; simp

/-- The four sides of the rectangle in one function. -/
def rim (y : ℝ → ℂ) (a b c d : ℝ) : ℝ → ℂ := fun t =>
  if t ≤ 1/2 then if 2*t ≤ 1/2 then y (a + 2*(2*t)*(b-a)) - y c else y b - y (c + (2*(2*t)-1)*(d-c))
  else if 2*t-1 ≤ 1/2 then y (b + 2*(2*t-1)*(a-b)) - y d else y a - y (d + (2*(2*t-1)-1)*(c-d))

variable {y : ℝ → ℂ} {a b c d : ℝ}

theorem rim_1 {t : ℝ} (h : t ∈ Icc (0 : ℝ) (1/4)) : rim y a b c d t = y (4*(b-a)*t + a) - y c := by
  unfold rim; rw [ite_eq_left (by linarith [h.2]), ite_eq_left (by linarith [h.2])]; congr 2; ring

theorem rim_2 {t : ℝ} (h : t ∈ Icc (1/4 : ℝ) (1/2)) : rim y a b c d t = y b - y (4*(d-c)*t + (2*c-d)) := by
  unfold rim; rw [ite_eq_left h.2]
  rcases h.1.eq_or_lt with rfl | h1
  · rw [ite_eq_left (by norm_num)]; congr 2 <;> ring
  · rw [ite_eq_right (by linarith)]; congr 2; ring

theorem rim_3 {t : ℝ} (h : t ∈ Icc (1/2 : ℝ) (3/4)) : rim y a b c d t = y (4*(b-a)*(5/4 - t) + (a - 2*(b-a))) - y d := by
  unfold rim
  rcases h.1.eq_or_lt with rfl | h1
  · rw [ite_eq_left le_rfl, ite_eq_right (by norm_num)]; congr 2 <;> ring
  · rw [ite_eq_right (not_le.2 h1), ite_eq_left (by linarith [h.2])]; congr 2; ring

theorem rim_4 {t : ℝ} (h : t ∈ Icc (3/4 : ℝ) 1) : rim y a b c d t = y a - y (4*(d-c)*(7/4 - t) + (c - 3*(d-c))) := by
  unfold rim; rw [ite_eq_right (by linarith [h.1])]
  rcases h.1.eq_or_lt with rfl | h1
  · rw [ite_eq_left (by norm_num)]; congr 2 <;> ring
  · rw [ite_eq_right (by linarith)]; congr 2; ring

/-- A piece on `[p, r]` which is `γ` in another clock. -/
theorem piece {γ G : ℝ → ℂ} {p r l m : ℝ} (hpr : p ≤ r) (hl : 0 ≤ l) (h : Nz γ (l*p+m) (l*r+m)) (e : EqOn G (fun t => γ (l*t+m)) (Icc p r)) :
    Nz G p r ∧ inc G p r = inc γ (l*p+m) (l*r+m) := by
  have hm : MapsTo (fun t => l*t+m) (Icc p r) (Icc (l*p+m) (l*r+m)) := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hn : Nz (fun t => γ (l*t+m)) p r := ⟨h.1.comp (by fun_prop) hm, fun t ht => h.2 _ (hm ht)⟩
  have hG : Nz G p r := ⟨hn.1.congr e, fun t ht => by rw [e ht]; exact hn.2 t ht⟩
  exact ⟨hG, by rw [inc_congr hpr hG e, inc_affine hpr hl h]⟩

/-- A piece in the reversed clock. -/
theorem piece' {γ G : ℝ → ℂ} {p r l m n : ℝ} (hpr : p ≤ r) (hl : 0 ≤ l) (h : Nz γ (l*(n-r)+m) (l*(n-p)+m)) (e : EqOn G (fun t => γ (l*(n-t)+m)) (Icc p r)) :
    Nz G p r ∧ inc G p r = -inc γ (l*(n-r)+m) (l*(n-p)+m) := by
  have h1 := piece (G := fun t => γ (l*t+m)) (p := n-r) (r := n-p) (by linarith) hl h fun t _ => rfl
  have hm : MapsTo (fun t => n-t) (Icc p r) (Icc (n-r) (n-p)) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hG : Nz G p r := ⟨(h1.1.1.comp (by fun_prop) hm).congr e, fun t ht => by rw [e ht]; exact h1.1.2 _ (hm ht)⟩
  exact ⟨hG, by rw [inc_congr hpr hG e, inc_rev hpr h1.1, h1.2]⟩

theorem nz_glue {G : ℝ → ℂ} {p m r : ℝ} (hp : p ≤ m) (hr : m ≤ r) (h1 : Nz G p m) (h2 : Nz G m r) : Nz G p r := by
  have hu : Icc p r = Icc p m ∪ Icc m r := (Icc_union_Icc_eq_Icc hp hr).symm
  refine ⟨?_, ?_⟩ <;> rw [hu]
  · exact h1.1.union_of_isClosed h2.1 isClosed_Icc isClosed_Icc
  · rintro s (hs | hs); exacts [h1.2 s hs, h2.2 s hs]

/-- **The increment along the four sides.** -/
theorem rim_inc (h : Gd y a b y c d) : Nz (rim y a b c d) 0 1 ∧ inc (rim y a b c d) 0 1 = box y a b y c d := by
  have hab := h.hab
  have hcd := h.hcd
  have hab' : 0 ≤ 4*(b-a) := by linarith
  have hcd' : 0 ≤ 4*(d-c) := by linarith
  obtain ⟨n1, i1⟩ := piece (G := rim y a b c d) (γ := fun s => y s - y c) (p := 0) (r := 1/4) (l := 4*(b-a)) (m := a) (by norm_num) hab'
    (by rw [show 4*(b-a)*0+a = a by ring, show 4*(b-a)*(1/4)+a = b by ring]; exact h.n1) fun t ht => rim_1 ht
  obtain ⟨n2, i2⟩ := piece (G := rim y a b c d) (γ := fun s => y b - y s) (p := 1/4) (r := 1/2) (l := 4*(d-c)) (m := 2*c-d) (by norm_num) hcd'
    (by rw [show 4*(d-c)*(1/4)+(2*c-d) = c by ring, show 4*(d-c)*(1/2)+(2*c-d) = d by ring]; exact h.n2) fun t ht => rim_2 ht
  obtain ⟨n3, i3⟩ := piece' (G := rim y a b c d) (γ := fun s => y s - y d) (p := 1/2) (r := 3/4) (l := 4*(b-a)) (m := a-2*(b-a)) (n := 5/4) (by norm_num) hab'
    (by rw [show 4*(b-a)*(5/4-3/4)+(a-2*(b-a)) = a by ring, show 4*(b-a)*(5/4-1/2)+(a-2*(b-a)) = b by ring]; exact h.n3) fun t ht => rim_3 ht
  obtain ⟨n4, i4⟩ := piece' (G := rim y a b c d) (γ := fun s => y a - y s) (p := 3/4) (r := 1) (l := 4*(d-c)) (m := c-3*(d-c)) (n := 7/4) (by norm_num) hcd'
    (by rw [show 4*(d-c)*(7/4-1)+(c-3*(d-c)) = c by ring, show 4*(d-c)*(7/4-3/4)+(c-3*(d-c)) = d by ring]; exact h.n4) fun t ht => rim_4 ht
  rw [show 4*(b-a)*0+a = a by ring, show 4*(b-a)*(1/4)+a = b by ring] at i1
  rw [show 4*(d-c)*(1/4)+(2*c-d) = c by ring, show 4*(d-c)*(1/2)+(2*c-d) = d by ring] at i2
  rw [show 4*(b-a)*(5/4-3/4)+(a-2*(b-a)) = a by ring, show 4*(b-a)*(5/4-1/2)+(a-2*(b-a)) = b by ring] at i3
  rw [show 4*(d-c)*(7/4-1)+(c-3*(d-c)) = c by ring, show 4*(d-c)*(7/4-3/4)+(c-3*(d-c)) = d by ring] at i4
  have n12 := nz_glue (by norm_num) (by norm_num) n1 n2
  have n123 := nz_glue (by norm_num) (by norm_num) n12 n3
  have n := nz_glue (by norm_num) (by norm_num) n123 n4
  refine ⟨n, ?_⟩
  rw [← inc_add n (m := 3/4) (by norm_num) (by norm_num), ← inc_add n123 (m := 1/2) (by norm_num) (by norm_num),
    ← inc_add n12 (m := 1/4) (by norm_num) (by norm_num), i1, i2, i3, i4, box]
  ring

theorem cat_cont {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) (h : F 1 = G 0) : Continuous (cat F G) := by
  unfold cat
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => ?_
  rw [ht]; norm_num; exact h

theorem cat_pt (F G : ℝ → ℂ) : (cat (fun t => pt (F t)) fun t => pt (G t)) = fun t => pt (cat F G t) := by
  funext t; unfold cat; split_ifs <;> rfl

theorem cat_maps {F G : ℝ → ℂ} {S : Set ℂ} (hF : MapsTo F (Icc 0 1) S) (hG : MapsTo G (Icc 0 1) S) : MapsTo (cat F G) (Icc 0 1) S := fun t ht => by
  unfold cat; split_ifs with h
  · exact hF ⟨by linarith [ht.1], by linarith⟩
  · exact hG ⟨by linarith, by linarith [ht.2]⟩

theorem join_pt {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) (h : F 1 = G 0) :
    (Curve.ofFun fun t => pt (F t)).join (Curve.ofFun fun t => pt (G t)) = Curve.ofFun fun t => pt (cat F G t) := by
  have cF : Continuous fun t => pt (F t) := OnePoint.continuous_coe.comp hF
  have cG : Continuous fun t => pt (G t) := OnePoint.continuous_coe.comp hG
  rw [join_fun cF.continuousOn cG.continuousOn (congrArg pt h), cat_pt]

theorem line_map (x z : ℝ) {g : SphereMap} {G : ℝ → ℂ} (hG : Continuous G) (h : ∀ t, g (realPt (x + t*(z-x))) = pt (G t)) :
    (linePiece x z).map g = Curve.ofFun fun t => pt (G t) := by
  have h1 : Continuous fun t : ℝ => realPt (x + t*(z-x)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  rw [linePiece, N62_7Fin.map_ofFun h1.continuousOn]
  · simp only [h]
  · simp only [h]; exact (OnePoint.continuous_coe.comp hG).continuousOn

/-- The loop of the text as one function. -/
theorem loop_eq (A : Curve) (f : SphereMap) (hy : ContinuousOn (fun s => value (f (A.run s))) unitInterval) (ha : a ∈ unitInterval) (hb : b ∈ unitInterval)
    (hc : c ∈ unitInterval) (hd : d ∈ unitInterval) : ContinuousOn (rim (fun s => value (f (A.run s))) a b c d) (Icc 0 1) ∧
    (let T := fun x : ℂ => value (f (A.run x.re))-value (f (A.run x.im))
     let P := (linePiece a b).map (fun x => pt ((value x).re+c*Complex.I))
     let Q := (linePiece c d).map (fun x => pt (b+(value x).re*Complex.I))
     let R := (linePiece b a).map (fun x => pt ((value x).re+d*Complex.I))
     let S := (linePiece d c).map (fun x => pt (a+(value x).re*Complex.I))
     ((P.join Q).join (R.join S)).map (pt ∘ T ∘ value)) = Curve.ofFun fun t => pt (rim (fun s => value (f (A.run s))) a b c d t) := by
  extract_lets T P Q R S
  set p : ℝ → ℂ := fun t => ((a + t*(b-a) : ℝ) : ℂ) + c*Complex.I with hp
  set q : ℝ → ℂ := fun t => b + ((c + t*(d-c) : ℝ) : ℂ)*Complex.I with hq
  set r : ℝ → ℂ := fun t => ((b + t*(a-b) : ℝ) : ℂ) + d*Complex.I with hr
  set s : ℝ → ℂ := fun t => a + ((d + t*(c-d) : ℝ) : ℂ)*Complex.I with hs
  have cp : Continuous p := by fun_prop
  have cq : Continuous q := by fun_prop
  have cr : Continuous r := by fun_prop
  have cs : Continuous s := by fun_prop
  have eP : P = Curve.ofFun fun t => pt (p t) := line_map a b cp fun t => rfl
  have eQ : Q = Curve.ofFun fun t => pt (q t) := line_map c d cq fun t => rfl
  have eR : R = Curve.ofFun fun t => pt (r t) := line_map b a cr fun t => rfl
  have eS : S = Curve.ofFun fun t => pt (s t) := line_map d c cs fun t => rfl
  have j1 : p 1 = q 0 := by simp only [hp, hq]; push_cast; ring
  have j2 : r 1 = s 0 := by simp only [hr, hs]; push_cast; ring
  have j3 : cat p q 1 = cat r s 0 := by
    unfold cat; norm_num; simp only [hq, hr]; push_cast; ring
  have k1 := cat_cont cp cq j1
  have k2 := cat_cont cr cs j2
  have k := cat_cont k1 k2 j3
  rw [eP, eQ, eR, eS, join_pt cp cq j1, join_pt cr cs j2, join_pt k1 k2 j3]
  -- the path stays in the square
  have lin : ∀ {x z : ℝ}, x ∈ unitInterval → z ∈ unitInterval → ∀ t ∈ Icc (0 : ℝ) 1, x + t*(z-x) ∈ unitInterval := fun {x z} hx hz t ht => by
    constructor <;> nlinarith [hx.1, hx.2, hz.1, hz.2, ht.1, ht.2]
  set Sq : Set ℂ := {z | z.re ∈ unitInterval ∧ z.im ∈ unitInterval} with hSq
  have mp : MapsTo p (Icc 0 1) Sq := fun t ht => ⟨by simpa [hp] using lin ha hb t ht, by simpa [hp] using hc⟩
  have mq : MapsTo q (Icc 0 1) Sq := fun t ht => ⟨by simpa [hq] using hb, by simpa [hq] using lin hc hd t ht⟩
  have mr : MapsTo r (Icc 0 1) Sq := fun t ht => ⟨by simpa [hr] using lin hb ha t ht, by simpa [hr] using hd⟩
  have ms : MapsTo s (Icc 0 1) Sq := fun t ht => ⟨by simpa [hs] using ha, by simpa [hs] using lin hd hc t ht⟩
  have mW := cat_maps (cat_maps mp mq) (cat_maps mr ms)
  have cT : ContinuousOn T Sq := (hy.comp Complex.continuous_re.continuousOn fun z hz => hz.1).sub (hy.comp Complex.continuous_im.continuousOn fun z hz => hz.2)
  have cR : ContinuousOn (fun t => T (cat (cat p q) (cat r s) t)) (Icc 0 1) := cT.comp k.continuousOn mW
  have cF : ContinuousOn (fun t => pt (T (cat (cat p q) (cat r s) t))) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn cR
  have key : (fun t => T (cat (cat p q) (cat r s) t)) = rim (fun s => value (f (A.run s))) a b c d := by
    funext t
    unfold cat rim
    split_ifs <;> simp [T, hp, hq, hr, hs]
  refine ⟨key ▸ cR, ?_⟩
  have cW : Continuous fun t => pt (cat (cat p q) (cat r s) t) := OnePoint.continuous_coe.comp k
  rw [N62_7Fin.map_ofFun cW.continuousOn cF, ← key]
  rfl

/-- **The second clause.** -/
theorem intervals_of (A : Curve) (f : SphereMap) (hy : ContinuousOn (fun s => value (f (A.run s))) unitInterval) (h : Nox fun s => value (f (A.run s))) :
    noCrossingIntervals A f := by
  intro a b c d ha hb hc hd hab hbc hcd T P Q R S L hL
  obtain ⟨cR, e⟩ := loop_eq A f hy ha hb hc hd
  replace e : L = _ := e
  set y : ℝ → ℂ := fun s => value (f (A.run s)) with hyd
  have cF : ContinuousOn (fun t => pt (rim y a b c d t)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn cR
  have off : ∀ t ∈ Icc (0 : ℝ) 1, rim y a b c d t ≠ 0 := fun t ht h0 => hL (by
    rw [e, N5_2.trace_ofFun cF]; exact ⟨t, ht, by simp only [h0]⟩)
  have sI : ∀ {u v : ℝ}, u ∈ unitInterval → v ∈ unitInterval → Icc u v ⊆ unitInterval := fun hu hv s hs => ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
  have tm : ∀ {u v s : ℝ}, u < v → s ∈ Icc u v → (s-u)/(v-u) ∈ Icc (0 : ℝ) 1 ∧ (s-u)/(v-u)*(v-u) = s-u := fun {u v s} huv hs => by
    have : 0 < v-u := by linarith
    exact ⟨⟨div_nonneg (by linarith [hs.1]) this.le, (div_le_one this).2 (by linarith [hs.2])⟩, div_mul_cancel₀ _ this.ne'⟩
  have g : Gd y a b y c d := by
    refine ⟨hab.le, hcd.le, hy.mono (sI ha hb), hy.mono (sI hc hd), fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs h0 => ?_⟩
    · obtain ⟨m1, m2⟩ := tm hcd hs
      have ht : 1 - (s-c)/(d-c)/4 ∈ Icc (3/4 : ℝ) 1 := ⟨by linarith [m1.2], by linarith [m1.1]⟩
      refine off _ (Icc_subset_Icc (by norm_num) (by norm_num) ht) ?_
      rw [rim_4 ht, sub_eq_zero, h0]; congr 1; linear_combination -m2
    · obtain ⟨m1, m2⟩ := tm hcd hs
      have ht : 1/4 + (s-c)/(d-c)/4 ∈ Icc (1/4 : ℝ) (1/2) := ⟨by linarith [m1.1], by linarith [m1.2]⟩
      refine off _ (Icc_subset_Icc (by norm_num) (by norm_num) ht) ?_
      rw [rim_2 ht, sub_eq_zero, h0]; congr 1; linear_combination -m2
    · obtain ⟨m1, m2⟩ := tm hab hs
      have ht : (s-a)/(b-a)/4 ∈ Icc (0 : ℝ) (1/4) := ⟨by linarith [m1.1], by linarith [m1.2]⟩
      refine off _ (Icc_subset_Icc (by norm_num) (by norm_num) ht) ?_
      rw [rim_1 ht, sub_eq_zero, ← h0]; congr 1; linear_combination m2
    · obtain ⟨m1, m2⟩ := tm hab hs
      have ht : 3/4 - (s-a)/(b-a)/4 ∈ Icc (1/2 : ℝ) (3/4) := ⟨by linarith [m1.2], by linarith [m1.1]⟩
      refine off _ (Icc_subset_Icc (by norm_num) (by norm_num) ht) ?_
      rw [rim_3 ht, sub_eq_zero, ← h0]; congr 1; linear_combination m2
  obtain ⟨n, i⟩ := rim_inc g
  rw [e]
  refine winds_of_fun n ?_ (i.trans (h a b c d ha.1 hbc.le hd.2 g))
  rw [rim_1 ⟨le_rfl, by norm_num⟩, rim_4 ⟨by norm_num, le_rfl⟩]
  congr 2 <;> ring

end IGBlueprint.Lib.N68_4Fin
