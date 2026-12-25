import IGBlueprint.Lib.PrintedP5OffArc
import IGBlueprint.Lib.PrintedP5PartBank
import IGBlueprint.Lib.PrintedP5LineNumber
import IGBlueprint.Lib.PrintedP5B1

/-!
# IG IV, Theorem 1.7: the height of a line

For almost every field each reference size `q` has an integer `N q` (`exists_number`). For a simple arc of the line one
canonical ray is chosen, and with it the integer which is left over. The choice is made from the three pieces of the line
only (`arcRule`), and it serves every field with these pieces (`arcRule_spec`): two such fields have the same line up to a
size past the arc, and there their functions differ by the difference of the two integers `N q`.

* `LineHeight`: the heights of one line and the rule for its arcs, for the mean off any closed set which contains the
  stopped line and has the values of the line at its banks;
* `exists_lineHeight`;
* `exists_isHeight`, `exists_isHeightPair`: the statements for one line and for two lines.

Three statements are named hypotheses: `CommonArc` (two rays which run through one arc), `ArcCanon` (every simple arc is
the path of a canonical ray) and `RayBanks` (the values of the mean of a stopped ray at its banks).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

/-- Every simple arc of a line, moved to the origin, is the path of a canonical ray which has bank values. -/
def ArcCanon (k : ℝ) : Prop :=
  ∀ (a : OffRay) (s r : ℝ), s < r → ContinuousOn a.pos (Icc s r) → InjOn a.pos (Icc s r) →
    ∃ (E : PlaneRay) (T : ℝ), E.canonicalTo T ∧ E.hasBanks (Seed.flow k 0 0) T ∧
      E.prefixTo T = (a.piece s r).map (translate (-a.pos s))

section Rule

variable {p : Seed} {φ v : ℝ} {b : Background}

/-- The triple `x` is a ray, a clock and an integer for the arc with the pieces `c₁`, `c₂`, `c₃`, in one good field. -/
def ArcCand (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (a : Fld b.U → OffRay) (K : Lbl → Fld b.U → Set ℂ) (V : Lbl → Fld b.U → ℂ → ℝ) (N : ℝ → Fld b.U → ℤ)
    (Ω : ℝ → Set (Fld b.U)) (c₁ c₂ c₃ : Curve) (x : PlaneRay × ℝ × ℤ) : Prop :=
  ∃ q > 0, ∃ f ∈ Ω q, ∃ s r : ℝ, 0 ≤ s ∧ s < r ∧ Hits a q f ∧ c₁ = offStopped (a f) q ∧ c₂ = (a f).liftedPart s ∧
    c₃ = (a f).liftedPart r ∧ x.1.canonicalTo x.2.1 ∧ x.1.hasBanks (sd p.q) x.2.1 ∧
    x.1.prefixTo x.2.1 = ((a f).piece s r).map (translate (-(a f).pos s)) ∧
    LineReads hk hG F φ w f (a f) (fun α => K α f) (fun α => V α f) s r x.1 x.2.1 (N q f + x.2.2)

/-- The rule for the arcs: any choice which serves one field. -/
def arcRule (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (a : Fld b.U → OffRay) (K : Lbl → Fld b.U → Set ℂ) (V : Lbl → Fld b.U → ℂ → ℝ) (N : ℝ → Fld b.U → ℤ)
    (Ω : ℝ → Set (Fld b.U)) : ArcRule := fun c₁ c₂ c₃ =>
  if H : ∃ x, ArcCand hk hG F φ w a K V N Ω c₁ c₂ c₃ x then H.choose else (default, 0, 0)

variable {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w : ℂ}
  {a : Fld b.U → OffRay} {K : Lbl → Fld b.U → Set ℂ} {V : Lbl → Fld b.U → ℂ → ℝ} {N : ℝ → Fld b.U → ℤ}
  {Ω : ℝ → Set (Fld b.U)}

/-- A line stopped at the size of the time `t` is its part up to `t`. -/
theorem offStopped_size {x : OffRay} (hx : Arcy x) {t : ℝ} (ht : 0 ≤ t) : offStopped x (x.size t) = x.liftedPart t :=
  congrArg x.liftedPart (offTime_size hx ht)

/-- **The rule serves every good field.** -/
theorem arcRule_spec (hS : CommonArc p.q) (hA : ArcCanon p.q)
    (H : ∀ q > 0, IsNumber hk hG F φ w b a K V q (N q) (Ω q)) {q : ℝ} (hq : 0 < q) {f : Fld b.U} (hf : f ∈ Ω q)
    (hh : Hits a q f) {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hi : InjOn (a f).pos (Icc s r)) :
    let x := arcRule hk hG F φ w a K V N Ω (offStopped (a f) q) ((a f).liftedPart s) ((a f).liftedPart r)
    x.1.canonicalTo x.2.1 ∧ x.1.hasBanks (sd p.q) x.2.1 ∧
      x.1.prefixTo x.2.1 = ((a f).piece s r).map (translate (-(a f).pos s)) ∧
      LineReads hk hG F φ w f (a f) (fun α => K α f) (fun α => V α f) s r x.1 x.2.1 (N q f + x.2.2) := by
  obtain ⟨s₀, c⟩ := (H q hq).2.1 f hf
  have ha := c.arcy
  have hex : ∃ x, ArcCand hk hG F φ w a K V N Ω (offStopped (a f) q) ((a f).liftedPart s) ((a f).liftedPart r) x := by
    obtain ⟨E, T, h1, h2, h3⟩ := hA (a f) s r hsr (Complex.continuous_exp.comp ha.1).continuousOn hi
    obtain ⟨n, hn⟩ := line_reads hS s₀ c hs hsr hi h1 h3
    refine ⟨(E, T, n - N q f), q, hq, f, hf, s, r, hs, hsr, hh, rfl, rfl, rfl, h1, h2, h3, ?_⟩
    show LineReads hk hG F φ w f (a f) (fun α => K α f) (fun α => V α f) s r E T (N q f + (n - N q f))
    rw [add_sub_cancel]
    exact hn
  have hx : ArcCand hk hG F φ w a K V N Ω (offStopped (a f) q) ((a f).liftedPart s) ((a f).liftedPart r)
      (arcRule hk hG F φ w a K V N Ω (offStopped (a f) q) ((a f).liftedPart s) ((a f).liftedPart r)) := by
    rw [show arcRule hk hG F φ w a K V N Ω (offStopped (a f) q) ((a f).liftedPart s) ((a f).liftedPart r) =
      hex.choose from dif_pos hex]
    exact hex.choose_spec
  generalize arcRule hk hG F φ w a K V N Ω (offStopped (a f) q) ((a f).liftedPart s) ((a f).liftedPart r) = x at hx ⊢
  obtain ⟨q', hq', f', hf', s', r', hs', hsr', hh', e1, e2, e3, h1, h2, h3, h4⟩ := hx
  obtain ⟨s₀', c'⟩ := (H q' hq').2.1 f' hf'
  have ha' := c'.arcy
  -- the sizes are read from the pieces
  have hqe : q = q' := (offTime_least ha.1 hh).1.2.symm.trans
    ((congrArg (fun c : Curve => Curve.clock c.rep 1) e1).trans (offTime_least ha'.1 hh').1.2)
  subst hqe
  have es : (a f').size s' = (a f).size s := (congrArg (fun c : Curve => Curve.clock c.rep 1) e2).symm
  have er : (a f').size r' = (a f).size r := (congrArg (fun c : Curve => Curve.clock c.rep 1) e3).symm
  have hr := hs.trans hsr.le
  have hr' := hs'.trans hsr'.le
  -- the two lines agree up to a size past the arc
  obtain ⟨S, hqS, hrS, hSr, he⟩ : ∃ S, q ≤ S ∧ (a f).size r ≤ S ∧ Hits a S f ∧
      offStopped (a f) S = offStopped (a f') S := by
    rcases le_total ((a f).size r) q with h | h
    · exact ⟨q, le_rfl, h, hh, e1⟩
    · refine ⟨(a f).size r, h, le_rfl, ⟨r, hr, rfl⟩, ?_⟩
      rw [offStopped_size ha hr, ← er, offStopped_size ha' hr', e3]
  have hS0 := hq.trans_le hqS
  have hsS : (a f).size s ≤ S := (size_mono ha hs hsr.le).trans hrS
  have hSr' : Hits a S f' := reached_of_eq ha.1 hS0 hSr he
  have ep : (a f).pos s = (a f').pos s' := congrArg Complex.exp
    (point_eq ha.1 ha'.1 hS0 hSr he ⟨hs, le_offTime ha hSr hsS⟩ ⟨hs', le_offTime ha' hSr' (es.trans_le hsS)⟩ es.symm)
  have epc : (a f).piece s r = (a f').piece s' r' := by
    have k := piece_same ha ha' hS0 hSr he (x := (a f).size s) (y := (a f).size r)
      ((size_start ha.1).ge.trans (size_mono ha le_rfl hs)) (size_lt ha hs hsr) hrS
    rw [offTime_size ha hs, offTime_size ha hr, ← es, ← er, offTime_size ha' hs', offTime_size ha' hr'] at k
    exact k
  have h3' : x.1.prefixTo x.2.1 = ((a f).piece s r).map (translate (-(a f).pos s)) := by
    rw [ep, epc]
    exact h3
  obtain ⟨n, hn⟩ := line_reads hS s₀ c hs hsr hi h1 h3'
  have J := (H q hq).up hS hq hqS hf hf' hSr he
  have k := LineReads.compare c c' s₀ s₀' hS0 hSr he J hs hsr hrS hs' hr' es er hn h4
  have en : N q f + x.2.2 = n := by omega
  exact ⟨h1, h2, h3', by rw [en]; exact hn⟩

/-- **The reading of the line** off a closed set `K₀` which contains the stopped line `K₁`. -/
theorem offRead_arcRule (hS : CommonArc p.q) (hA : ArcCanon p.q) (hv : φ * (sd p.q).σ = v)
    (H : ∀ q > 0, IsNumber hk hG F φ w b a K V q (N q) (Ω q)) {q : ℝ} (hq : 0 < q) {f : Fld b.U} (hf : f ∈ Ω q)
    {T : ℝ} (hqT : q ≤ T) (hr : Hits a T f) {K₁ K₀ : Set ℂ} (hK₀ : IsClosed K₀) (h10 : K₁ ⊆ K₀)
    (hsub : (a f).pos '' Icc 0 (offTime (a f) T) ⊆ K₁) {M : Fld b.U} (hM : HarmonicDist M (points b.U \ K₀))
    (hbk : Banked b.U w K₁ K₀ (hvalue M) (fun α => K α f) fun α => V α f) :
    offRead p (arcRule hk hG F φ w a K V N Ω) q (a f) (Icc 0 (offTime (a f) T)) v
      ((N q f + (0 : Fld b.U → ℤ) f : ℤ) * period p.q) K₀ M := by
  intro s r hsr hJ hi
  obtain ⟨s₀, c⟩ := (H q hq).2.1 f hf
  have hs : 0 ≤ s := (hJ (left_mem_Icc.2 hsr.le)).1
  have hm := time_mem c.arcy hr ⟨hq.le, hqT⟩
  obtain ⟨h1, h2, h3, h4⟩ := arcRule_spec hS hA H hq hf ⟨_, hm.1.1, hm.2⟩ hs hsr hi
  refine ⟨h1, h2, h3, offArc_of_reads hK₀ h10 hM s₀ c hbk hs hsr hi ((image_mono hJ).trans hsub) h1 h2 h3 h4 ?_⟩
  rw [hv, Pi.zero_apply, add_zero]
  push_cast
  ring

end Rule

variable {b : Background} {p : Seed}

/-- The heights `N` of the line `a`, with the rule `W` for its arcs. -/
structure LineHeight (b : Background) (p : Seed) (v : ℝ) (a : Fld b.U → OffRay) (W : ArcRule) (N : ℝ → Fld b.U → ℤ) :
    Prop where
  meas : ∀ q, Measurable (N q)
  change : ∀ q q' : ℝ, 0 < q → q ≤ q' → ∃ D : Curve → ℤ, Measurable D ∧
    ∀ᵐ f ∂b.law, (∃ t : ℝ, 0 ≤ t ∧ (a f).size t = q') → N q f = N q' f + D (offStopped (a f) q')
  /-- `M` is harmonic off a closed set `K₀` which contains the stopped line, and has at the banks of the line the values
  of a mean `M₁` of the line alone. -/
  read : ∀ T, LineStop b a T → ∀ M₁, LineMean b a T M₁ → ∀ (K₀ : Fld b.U → Set ℂ) (M : Fld b.U → Fld b.U),
    (∀ᵐ f ∂b.law, IsClosed (K₀ f) ∧ offSet (offStopped (a f) (T f)) ⊆ K₀ f ∧ HarmonicDist (M f) (points b.U \ K₀ f)) →
    (∀ᵐ f ∂b.law, ∀ (g : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart g R →
      (∀ y ∈ Ioo (-R) R, g (y : ℂ) ∈ offSet (offStopped (a f) (T f))) → MapsTo g (halfDisk R) (points b.U \ K₀ f) →
      ∀ y ∈ Ioo (-R) R,
        Tendsto (fun x => hvalue (M f) (g x) - hvalue (M₁ f) (g x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) →
    ∀ q > 0, ∀ᵐ f ∂b.law, q ≤ T f →
      offRead p W q (a f) (Icc 0 (offTime (a f) (T f))) v ((N q f + (0 : Fld b.U → ℤ) f : ℤ) * period p.q) (K₀ f) (M f)

/-- **Every line has heights.** -/
theorem exists_lineHeight (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hS : CommonArc p.q)
    (hA : ArcCanon p.q)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p hk hG F)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ} {a : Fld b.U → OffRay}
    (ha : OffGraph b p u v a) : ∃ W N, LineHeight b p v a W N := by
  by_cases hex : ∃ T₀, LineStop b a T₀
  swap
  · exact ⟨fun _ _ _ => (default, 0, 0), fun _ _ => 0, fun _ => measurable_const,
      fun _ _ _ _ => ⟨fun _ => 0, measurable_const, ae_of_all _ fun _ _ => (add_zero _).symm⟩,
      fun T hT => absurd ⟨T, hT⟩ hex⟩
  obtain ⟨T₀, hT₀⟩ := hex
  obtain ⟨-, -, -, M₀, hM₀⟩ := offStopped_local_germ hb hp hk.2 h0 hu ha hT₀.1 hT₀.2
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hk
  obtain ⟨φ, hv⟩ : ∃ φ : ℝ, φ * (sd p.q).σ = v := ⟨v / (sd p.q).σ, div_mul_cancel₀ v (N28_2Fin.σ_ne (good hk) hk.2)⟩
  obtain ⟨C, Mr, hr, hs⟩ := exists_samples hb hp hk hG hF (h3 hG F hF) φ (Complex.exp u)
  have hN : ∀ q : ℝ, ∃ N : Fld b.U → ℤ, Measurable N ∧ ∃ Ω : Set (Fld b.U), 0 < q →
      IsNumber hk hG F φ (Complex.exp u) b a (fun α h => (C α h).finiteTrace) (fun α h => hvalue (Mr α h)) q N Ω :=
    fun q => by
      by_cases hq : 0 < q
      · obtain ⟨N, h1, Ω, h2⟩ := exists_number hb hp hk hG hF hv h0 hu hS ha hT₀ hM₀ hr hs hq
        exact ⟨N, h1, Ω, fun _ => h2⟩
      · exact ⟨0, measurable_const, ∅, fun h => absurd h hq⟩
  choose N hNm Ω H using hN
  refine ⟨arcRule hk hG F φ (Complex.exp u) a (fun α h => (C α h).finiteTrace) (fun α h => hvalue (Mr α h)) N Ω, N, hNm,
    fun q q' hq hqq => number_change (H q hq) (H q' (hq.trans_le hqq)) hS (hNm q) (hNm q') ha.1 hT₀ hq hqq, ?_⟩
  intro T hT M₁ hM₁ K₀ M hK hbk q hq
  filter_upwards [ae_stand hb hp hk hG hF hv h0 hu ha hT hM₁ hr hs, hK, hbk, (H q hq).1] with f st k1 k2 hf hqT
  refine offRead_arcRule hS hA hv H hq hf hqT st.reach k1.1 k1.2.1 (offSet_stopped st.clear.arcy.1 _).ge k1.2.2 ?_
  intro α hα g R hg g1 g2 y hy
  have t1 := k2 g R hg (fun y hy => (g1 y hy).1) (fun z hz => (g2 hz).1) y hy
  have t2 := st.common α hα g R hg g1 (fun z hz => ⟨⟨(g2 hz).1.1, fun h => (g2 hz).1.2 (k1.2.1 h)⟩, (g2 hz).2⟩) y hy
  have t := t1.add t2
  rw [add_zero] at t
  exact t.congr fun z => by ring

/-- The window off a stopped line. -/
theorem line_wall (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (h0 : 0 ∈ points b.U) {u : ℂ}
    (hu : Complex.exp u ∈ points b.U) {v : ℝ} {a : Fld b.U → OffRay} (ha : OffGraph b p u v a) {T : Fld b.U → ℝ}
    (hT : LineStop b a T) :
    ∀ᵐ h ∂b.law, b.wall (win (points b.U \ offSet (offStopped (a h) (T h)))) = offSet (offStopped (a h) (T h)) ∧
      b.allowed (win (points b.U \ offSet (offStopped (a h) (T h)))) ∧
      IsCompact (b.wall (win (points b.U \ offSet (offStopped (a h) (T h))))) ∧
      IsConnected (b.wall (win (points b.U \ offSet (offStopped (a h) (T h))))) := by
  filter_upwards [(line_facts hb hp hk h0 hu ha hT).2.1] with h hh
  have e := N25_1.wall_win_sdiff hh.1.isClosed hh.2.2.1
  exact ⟨e, hh.2.2.2, by rw [e]; exact hh.1, by rw [e]; exact hh.2.1⟩

/-- The heights of a line stand on the mean of the stopped line. -/
theorem LineHeight.isHeight (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (h0 : 0 ∈ points b.U) {u : ℂ}
    (hu : Complex.exp u ∈ points b.U) {v : ℝ} {a : Fld b.U → OffRay} (ha : OffGraph b p u v a) {W : ArcRule}
    {N : ℝ → Fld b.U → ℤ} (H : LineHeight b p v a W N) : IsHeight b p v a W N := by
  refine ⟨H.meas, H.change, fun T hT M hM => ⟨0, measurable_const, fun _ => rfl, ?_⟩⟩
  refine H.read T hT M hM _ M ?_ (ae_of_all _ fun f g R _ _ _ y _ => ?_)
  · filter_upwards [(line_facts hb hp hk h0 hu ha hT).2.1, hM.mean.2.2.2.1] with f h1 h2
    rw [points_off h1.1] at h2
    exact ⟨h1.1.isClosed, Subset.rfl, h2⟩
  · simp only [sub_self]
    exact tendsto_const_nhds

/-- **One line.** -/
theorem exists_isHeight (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hS : CommonArc p.q)
    (hA : ArcCanon p.q)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p hk hG F)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ} {a : Fld b.U → OffRay}
    (ha : OffGraph b p u v a) : ∃ W N, IsHeight b p v a W N := by
  obtain ⟨W, N, H⟩ := exists_lineHeight hb hp hk hS hA h3 h0 hu ha
  exact ⟨W, N, H.isHeight hb hp hk h0 hu ha⟩

/-- **Two lines.** The heights of two lines of one field stand together on the union of the stopped lines. -/
theorem exists_isHeightPair (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hS : CommonArc p.q)
    (hA : ArcCanon p.q)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p hk hG F)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂) :
    ∃ (W₁ W₂ : ArcRule) (N₁ N₂ : ℝ → Fld b.U → ℤ), IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ := by
  obtain ⟨W₁, N₁, H₁⟩ := exists_lineHeight hb hp hk hS hA h3 h0 hu₁ hF₁
  obtain ⟨W₂, N₂, H₂⟩ := exists_lineHeight hb hp hk hS hA h3 h0 hu₂ hF₂
  refine ⟨W₁, W₂, N₁, N₂, H₁.isHeight hb hp hk h0 hu₁ hF₁, H₂.isHeight hb hp hk h0 hu₂ hF₂, ?_⟩
  intro T₁ T₂ hT₁ hT₂ M hM
  refine ⟨0, measurable_const, fun _ => rfl, fun q₁ hq₁ q₂ hq₂ => ?_⟩
  obtain ⟨-, -, -, M₁, hM₁⟩ := offStopped_local_germ hb hp hk.2 h0 hu₁ hF₁ hT₁.1 hT₁.2
  obtain ⟨-, -, -, M₂, hM₂⟩ := offStopped_local_germ hb hp hk.2 h0 hu₂ hF₂ hT₂.1 hT₂.2
  have fK := (offStopped_local_two_germ hb hp hk.2 h0 hu₁ hu₂ hF₁ hF₂ hT₁.1 hT₂.1 hT₁.2 hT₂.2).2.1
  have wl₁ := line_wall hb hp hk h0 hu₁ hF₁ hT₁
  have wl₂ := line_wall hb hp hk h0 hu₂ hF₂ hT₂
  have hM' : LocalRecord b (fun f => (offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f)))
    (fun f => win (points b.U \ (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))))) M := hM
  have l₁ : ∀ f, win (points b.U \ (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f)))) ≤
      win (points b.U \ offSet (offStopped (F₁ f) (T₁ f))) := fun f =>
    interior_mono (sdiff_subset_sdiff_right subset_union_left)
  have l₂ : ∀ f, win (points b.U \ (offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f)))) ≤
      win (points b.U \ offSet (offStopped (F₂ f) (T₂ f))) := fun f =>
    interior_mono (sdiff_subset_sdiff_right subset_union_right)
  have B₁ := part_bank hb hp hk hM₁ hM' (wl₁.mono fun _ h => h.2) measurable_fst (fun _ => rfl) l₁
  have B₂ := part_bank hb hp hk hM₂ hM' (wl₂.mono fun _ h => h.2) measurable_snd (fun _ => rfl) l₂
  have R₁ := H₁.read T₁ hT₁ M₁ hM₁
    (fun f => offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))) M
    (by
      filter_upwards [fK, hM'.mean.2.2.2.1] with f h1 h2
      rw [points_off h1.1] at h2
      exact ⟨h1.1.isClosed, subset_union_left, h2⟩)
    (by
      filter_upwards [fK, B₁, wl₁] with f h1 h2 h4 g R hg g1 g2
      exact h2 g R hg (fun y hy => by rw [h4.1]; exact g1 y hy) (by rw [points_off h1.1]; exact g2)) q₁ hq₁
  have R₂ := H₂.read T₂ hT₂ M₂ hM₂
    (fun f => offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f))) M
    (by
      filter_upwards [fK, hM'.mean.2.2.2.1] with f h1 h2
      rw [points_off h1.1] at h2
      exact ⟨h1.1.isClosed, subset_union_right, h2⟩)
    (by
      filter_upwards [fK, B₂, wl₂] with f h1 h2 h4 g R hg g1 g2
      exact h2 g R hg (fun y hy => by rw [h4.1]; exact g1 y hy) (by rw [points_off h1.1]; exact g2)) q₂ hq₂
  filter_upwards [R₁, R₂] with f h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.PrintedP5
