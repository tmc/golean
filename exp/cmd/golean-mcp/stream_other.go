//go:build !unix

package main

import "os"

func stream(f *os.File) (*os.File, error) { return f, nil }
