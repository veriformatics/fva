(module
  (type $s (struct (field (mut i32))))
  (global $g (ref $s) (struct.new $s (i32.const 7)))
  (global $wrapped (ref extern) (extern.convert_any (global.get $g)))
  (memory (export "memory") 1)
  (func (export "_start")
    global.get $g i32.const 9 struct.set $s 0
    global.get $wrapped any.convert_extern ref.cast (ref $s) struct.get $s 0
    i32.const 9 i32.ne if unreachable end))
