/-
由 tools/check.py 接在 HegelCommunity.lean 之后独立检查。
旧 Measure 把全部前提的合取值和所选观测一起给出，问题是前提蕴涵结论。
本文件解释这种安排与只看满足前提的赋值的关系。无关原作者的语义主张。
-/
namespace LL3Measure
open Grid Tension
variables {X O : Type} (p q : X → bool) (e : X → O)

-- 提供前提合取的真值后，能判定蕴涵恰好等于只在前提真时能回答结论。
theorem restricted :
  Reads (λ x, (p x, e x)) (λ x, impB (p x) (q x) = tt) ↔
  ∃ d : O → Prop, ∀ x, p x = tt → (d (e x) ↔ q x = tt) :=
begin
  split,
  { intro r, cases r with d hd, refine ⟨λ o, d (tt,o),_⟩,
    intros x hx, have a : d (p x,e x) ↔ impB (p x) (q x) = tt := hd x, rw [hx] at a, exact a },
  { intro r, cases r with d hd,
    refine ⟨λ z, z.1 = tt → d z.2,_⟩, intro x,
    show (p x = tt → d (e x)) ↔ impB (p x) (q x) = tt,
    cases h : p x,
    { split, { intro k, exact rfl }, { intros k f, cases f } },
    { split,
      { intro k, exact (hd x h).mp (k rfl) },
      { intros k h', exact (hd x h).mpr k } } }
end

-- 产生冲突的两份赋值都必须满足前提，所看各值相同，结论一真一假。
theorem conflicting :
  Clash (λ x, (p x, e x)) (λ x, impB (p x) (q x) = tt) ↔
  ∃ x y, p x = tt ∧ p y = tt ∧ e x = e y ∧ q x = tt ∧ ¬ q y = tt :=
begin
  split,
  { intro c, cases c with x h, cases h with y hy,
    change (p x,e x) = (p y,e y) ∧ impB (p x) (q x) = tt ∧ ¬ impB (p y) (q y) = tt at hy,
    have a := congr_arg (@prod.fst bool O) hy.1,
    have b := congr_arg (@prod.snd bool O) hy.1,
    change p x = p y at a,
    have py : p y = tt,
    { cases h : p y,
      { apply false.elim, apply hy.2.2, rw [h], exact rfl },
      { exact rfl } },
    have px := a.trans py,
    have pos := hy.2.1, have neg := hy.2.2,
    rw [px] at pos, rw [py] at neg,
    exact ⟨x,y,px,py,b,pos,neg⟩ },
  { intro c, cases c with x h, cases h with y h,
    cases h with px h, cases h with py h, cases h with e' qs,
    refine ⟨x,y,_,_,_⟩,
    { change (p x,e x) = (p y,e y), rw [px,py,e'] },
    { change impB (p x) (q x) = tt, rw [px], exact qs.1 },
    { change ¬ impB (p y) (q y) = tt, rw [py], exact qs.2 } }
end

-- 当输出是布尔值时，不需把无冲突的构造性判据加强到任意命题。
theorem boolean_decoder :
  Reads e (λ x, q x = tt) ↔ ¬ Clash e (λ x, q x = tt) :=
begin
  split,
  { intros read c, exact Tension.obstruction c read },
  { intro h, apply (Tension.descent _ _).mpr, intros x y eq,
    split,
    { intro qx, cases k : q y,
      { exact false.elim (h ⟨x,y,eq,qx,λ z, bool.no_confusion (k.symm.trans z)⟩) },
      { exact rfl } },
    { intro qy, cases k : q x,
      { exact false.elim (h ⟨y,x,eq.symm,qy,λ z, bool.no_confusion (k.symm.trans z)⟩) },
      { exact rfl } } }
end

-- 不能删去是否满足前提这个观测。取前提为输入本身，目标恒假，其他观测恒定。
theorem premise_bit_matters :
  Reads (λ b : bool, (b,())) (λ b, impB b ff = tt) ∧
  ¬ Reads (λ b : bool, ()) (λ b, impB b ff = tt) :=
begin
  split,
  { exact ⟨λ z, impB z.1 ff = tt, λ b, iff.rfl⟩ },
  { exact Tension.obstruction ⟨ff,tt,rfl,rfl,λ e, bool.no_confusion e⟩ }
end
end LL3Measure
